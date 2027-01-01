"""Reassemble the common-toolchain build from authenticated local sources."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
DEGREE_QUESTION = "ExternalDegreeQuestion"
MODULE = "OAI.NumberTheory.ExtendedRiemannHypothesis.FormalConjectures"
IMPORT = re.compile(r"^(?:(?:public|meta|private) +)*import +(?:all +)?(OAI\.[\w.]+)", re.M)
MATHLIB = "a7bad5ae42e320dcf36ebf887120108d5239c727"
TOOLCHAIN = "leanprover/lean4:v4.37.0-rc2"


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def digest(files):
    """Bind both the relative paths and the file contents, ignoring build products."""
    h = hashlib.sha256()
    for name, data in sorted(files.items()):
        h.update(name.encode() + b"\0" + hashlib.sha256(data).digest())
    return h.hexdigest()


def sources(root):
    result = {}
    for folder, dirs, files in os.walk(root):
        dirs[:] = [p for p in dirs if not p.startswith(".")]
        for name in files:
            if name.endswith(".lean") or name in {"lakefile.toml", "lake-manifest.json", "lean-toolchain"}:
                path = Path(folder, name)
                result[path.relative_to(root).as_posix()] = path.read_bytes()
    return result


def zeta(root):
    files = {"LICENSE": (root / "LICENSE").read_bytes()}
    pending = [MODULE]
    while pending:
        mod = pending.pop()
        require(re.fullmatch(r"OAI(?:\.\w+)+", mod), "Bad import " + mod)
        name = mod.replace(".", "/") + ".lean"
        if name not in files:
            files[name] = (root / "lean" / name).read_bytes()
            pending.extend(IMPORT.findall(files[name].decode()))
    return files


SPECTRA_HASH = "bb9c4e81c21224b6f89ceb7c6e5ce33a98228bf87ee3633fd129ab68d8083294"
HILBERT_HASH = "99f4787e1d8c3935e6fec185b3b0f908d048e724c2f037c92fb4ce4e2dd00327"
OAI_HASH = "d009f9467da36b8ccb99919e5d27c07663210b6312617d7a4445e646ae2fe9e2"
QUESTION_HASH = "871202bd1c397cdce9d8c8a1621c0d3e3414fc2abf8db4759e1e708ee209ef3d"
AFTER = {
    "app": "18af1654676330451917948506570fc8fef1415b9b5a27260c9e113a8182edff",
    "lift": "e2c694e1f2ec1bd69666caf7bbb47de130f3e259e02b20b1e75c5d183838fbcc",
}


def adjust(name, files):
    """Each replacement records a 1-based line, its source and the replacement."""
    edits = json.loads((HERE / (name + ".json")).read_text())
    for path, changes in edits.items():
        lines = files[path].decode().splitlines(keepends=True)
        for line, old, new in reversed(changes):
            a = line - 1
            b = a + len(old.splitlines())
            require("".join(lines[a:b]) == old, f"Source mismatch at {path}:{line}")
            lines[a:b] = [new]
        files[path] = "".join(lines).encode()
    require(digest(files) == AFTER[name], "Unexpected edits in " + name)
    print(name, len(edits), "files changed in the copy")
    if name == "lift":
        # Make the local modifications explicit while preserving all original notices.
        notice = b"\n-- Modified for the product spectra check with Lean 4.37.0-rc2.\n"
        for path in edits:
            files[path] += notice


def save(root, files):
    for name, data in files.items():
        path = root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        with path.open("xb") as out:
            out.write(data)


def make_questions(tw, challenge):
    """Turn just the requested theorem of each public question into a comparison axiom."""
    s = challenge.decode()
    require(s.count("public import Mathlib\n") == 1, "Unexpected ERH imports")
    part = s[s.index("namespace ERH\n"):s.index("end ERH\n")]
    sig, tail = part.split(":= by")
    require(tail.strip() == "sorry", "Unexpected ERH question")
    qs = ("module\npublic import Mathlib\n@[expose] public section\nnamespace OAI.NumberTheory\n"
          + sig.replace("theorem extended_riemann_hypothesis", "axiom extended_riemann_hypothesis")
          + "\nend ERH\nend OAI.NumberTheory\n")
    # Keep the challenge's attribution in the generated file as well.
    qs = s[:s.index("module\n")] + qs
    s = tw["Challenge.lean"].decode()
    prefix, rest = s.split("theorem exceptional_specializations :")
    sig, rest = rest.split(":= by", 1)
    require(rest.lstrip().startswith("sorry\n"), "Unexpected Hilbert question")
    qh = prefix + "axiom exceptional_specializations :" + sig.rstrip() + "\n\nend Hilbert326.Revised\n"
    qa = ("module\npublic import ProductStatement\npublic section\n"
          "namespace Sumsets.Spectra.IntegerFamily.Distribution\n"
          "axiom full_two : Paper\nend Sumsets.Spectra.IntegerFamily.Distribution\n")
    return {"ZetaQuestion.lean": qs.encode(), "HilbertQuestion.lean": qh.encode(),
            DEGREE_QUESTION + ".lean": qa.encode()}


def setup(spectra, hilbert, openai, challenge, out):
    app, tw, lift = sources(spectra), sources(hilbert), zeta(openai)
    question = challenge.read_bytes()
    require(digest(app) == SPECTRA_HASH, "Wrong spectra project")
    require(digest(tw) == HILBERT_HASH, "Wrong Hilbert project")
    require(digest(lift) == OAI_HASH, "Wrong ERH source tree")
    names = ({*lift, "ComparatorChallenges/ExtendedRiemannHypothesis.lean"} - {"LICENSE"})
    sparse = ["/LICENSE", *("/lean/" + path for path in sorted(names))]
    require(sparse == (HERE / "zeta.paths").read_text().splitlines(), "Wrong sparse checkout list")
    require(hashlib.sha256(question).hexdigest() == QUESTION_HASH, "Wrong ERH challenge")
    require(tw["lean-toolchain"].decode().strip() == TOOLCHAIN, "Wrong toolchain")
    require((HERE / "LICENSE.openai").read_bytes() == lift["LICENSE"], "Wrong license")
    print("All source fingerprints match.")
    adjust("app", app)
    adjust("lift", lift)

    cfg = json.loads(tw["lake-manifest.json"])
    cfg["name"] = "products"
    cfg["packages"] = [p for p in cfg["packages"] if p["type"] == "git"]
    libs = hilbert.resolve() / ".lake/packages"
    for p in cfg["packages"]:
        revision = subprocess.check_output(
            ["git", "-C", libs / p["name"], "rev-parse", "HEAD"], text=True).strip()
        require(revision == p["rev"], "Wrong dependency revision for " + p["name"])
    app["lake-manifest.json"] = json.dumps(cfg).encode()
    app["lakefile.toml"] = app["lakefile.toml"].replace(
        b'mathlib4.git"', b'mathlib4"').replace(b'"v4.37.1"', f'"{MATHLIB}"'.encode())
    app["lean-toolchain"] = tw["lean-toolchain"]
    tests = {p.name: p.read_bytes() for p in HERE.glob("Product*.lean")}
    tests.update({p.name: p.read_bytes()
                  for p in (HERE.parents[1] / "spectra/transition").glob("Backward*.lean")})
    questions = make_questions(tw, question)
    # A local question must never shadow a transitive import of itself.
    duplicates = (app.keys() & tests.keys()) | (questions.keys() & (app.keys() | tests.keys()))
    require(not duplicates, "Module name collision: " + ", ".join(sorted(duplicates)))
    out.mkdir()
    save(out / "app", app)
    save(out / "lift", lift)
    save(out / "test", tests)
    save(out / "questions", questions)
    (out / "app/.lake").mkdir()
    (out / "app/.lake/packages").symlink_to(libs, target_is_directory=True)
    (out / "tw").symlink_to(hilbert.resolve(), target_is_directory=True)
    for name, files in [("app", app), ("lift", lift), ("test", tests), ("questions", questions)]:
        print(name, len(files), digest(files))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("spectra", type=Path, help="the assembled Lean 4.37.1 project")
    cli.add_argument("hilbert", type=Path, help="unmodified Hilbert proof with its Lake dependencies")
    cli.add_argument("openai", type=Path, help="openai/math checkout, optionally sparse")
    cli.add_argument("challenge", type=Path, help="upstream ExtendedRiemannHypothesis.lean")
    cli.add_argument("out", type=Path, help="new directory for the isolated proof")
    args = cli.parse_args()
    setup(args.spectra, args.hilbert, args.openai, args.challenge, args.out)
