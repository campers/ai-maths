"""Build the Lean sources from scratch and check the exported proof terms."""

from argparse import ArgumentParser
from json import dumps, loads
from pathlib import Path
import re
from shutil import copyfile, copyfileobj
from subprocess import run
from sys import executable
from tempfile import TemporaryDirectory
from time import monotonic

HERE = Path(__file__).resolve().parent
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
MATHLIB = "58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf"
ENTRY = "NicolasProof"
ANSWER = "Nicolas.answer_comparison"
REPLAY = ["TauCeti.NumberTheory.Chebyshev.DeLaValleePoussin", "ComparisonProof", ENTRY]


def cache(args):
    modules = set()
    for path in HERE.glob("*.lean"):
        modules.update(re.findall(r"^(?:public )?import (Mathlib\.\S+)", path.read_text(), re.M))
    run(["lake", "exe", "cache", "get", *sorted(modules)], cwd=HERE, check=True)
    run([executable, "-I", "-B", "-W", "error", HERE / "tau_sources.py",
         args.archive.resolve(), "--cache"], cwd=HERE, check=True)


def prepare(work):
    # Reuse only the external dependency cache, never the author's local oleans.
    packages = HERE / ".lake/packages"
    repo = packages / "mathlib"
    if not (repo / ".lake/build").is_dir():
        raise RuntimeError("Fetch the Mathlib cache first. See formal/README.md")
    pinned = loads((HERE / "lake-manifest.json").read_text())["packages"]
    revision = next(p["rev"] for p in pinned if p["name"] == "mathlib")
    actual = run(["git", "rev-parse", "HEAD"], cwd=repo, check=True,
                 capture_output=True, text=True).stdout.strip()
    if revision != MATHLIB or actual != revision:
        raise RuntimeError("Mathlib revision mismatch")
    (work / ".lake").mkdir()
    (work / ".lake/packages").symlink_to(packages.resolve(), target_is_directory=True)
    for f in [*HERE.glob("*.lean"), HERE / "lakefile.toml", HERE / "lean-toolchain",
              HERE / "lake-manifest.json"]:
        copyfile(f, work / f.name)


def verify(work, args):
    prepare(work)

    def check(*argv, stdout=None):
        start = monotonic()
        proc = run(argv, cwd=work, check=True, stdout=stdout)
        print(" ".join(map(str, argv)), f"({monotonic()-start:.2f} s)", flush=True)
        return proc

    check("lean", "--version")
    check(executable, "-I", "-B", "-W", "error", HERE / "tau_sources.py",
          args.archive.resolve(), "--stage", work)
    with (work / "lakefile.toml").open("a") as f:
        f.write('\n[[lean_lib]]\nname = "TauCeti"\nleanOptions = { autoImplicit = true }\n'
                '\n[[lean_lib]]\nname = "NicolasProof"\n')
    check("lake", "--wfail", "build", "+" + ENTRY)
    audit = "Audit.lean"
    with (work / "audit.txt").open("wb") as out:
        check("lake", "env", "lean", "-DwarningAsError=true", audit, stdout=out)
    report = (work / "audit.txt").read_text()
    print(report, flush=True)
    # Lean can wrap the axiom list of a long declaration over two lines.
    report = re.sub(r",\n\s+", ", ", report)
    names = [line.split()[-1] for line in (work / audit).read_text().splitlines()
             if line.startswith("#print axioms ")]
    expected = [f"'{name}' depends on axioms: [{', '.join(AXIOMS)}]" for name in names]
    lines = [s for s in report.splitlines() if " depends on axioms:" in s]
    if ANSWER not in names or sorted(lines) != sorted(expected):
        raise RuntimeError("Unexpected or missing axiom reports")
    print(f"{len(names)} exact axiom reports including {ANSWER}", flush=True)
    if args.lean_only:
        return

    for name in REPLAY:
        check("lake", "env", "leanchecker", "--verbose", name)
    proof = work / "proof.ndjson"
    with proof.open("wb") as out:
        check("lake", "env", "leanexport", ENTRY, "--", *names, stdout=out)
    print(f"Exported {len(names)} targets in {proof.stat().st_size:,} bytes", flush=True)
    # The combined export is large. Use Lean for module replay, then
    # check the entire transitive proof export with all three tools below.
    for tool in ("con-ron", "con-leche"):
        check("lake", "env", tool, "--verified", proof.name)
    config = {
        "export_file_path": str(proof),
        "permitted_axioms": AXIOMS,
        "unpermitted_axiom_hard_error": True,
        "nat_extension": True,
        "string_extension": True,
        "num_threads": 4,
    }
    (work / "pass.json").write_text(dumps(config))
    check("lake", "env", "nanoda_bin", "pass.json")
    config["permitted_axioms"] = AXIOMS[1:]
    (work / "reject.json").write_text(dumps(config))
    test = run(["lake", "env", "nanoda_bin", "reject.json"], cwd=work,
               capture_output=True, text=True)
    if test.returncode == 0 or 'unpermitted axiom "propext"' not in test.stderr + test.stdout:
        raise RuntimeError("Expected rejection without propext")
    print("Control passed. Nanoda rejected the same export without propext.")
    if args.export:
        with proof.open("rb") as inp, args.export.open("xb") as out:
            copyfileobj(inp, out)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("archive", type=Path, help="Pinned Tau Ceti .tar.gz")
    modes = cli.add_mutually_exclusive_group()
    modes.add_argument("--cache", action="store_true", help="Fetch dependencies only")
    modes.add_argument("--lean-only", action="store_true", help="Build and audit without replay")
    modes.add_argument("--export", type=Path, help="Keep the checked export at a new path")
    opts = cli.parse_args()
    if opts.cache:
        cache(opts)
    else:
        with TemporaryDirectory(prefix="orders-") as tmp:
            verify(Path(tmp), opts)
