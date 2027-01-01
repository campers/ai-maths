"""Build the Lean sources from scratch and check the exported proof terms."""

from argparse import ArgumentParser
from json import dumps, loads
from pathlib import Path
import re
from shutil import copyfile, copyfileobj
from subprocess import run
from tempfile import TemporaryDirectory
from time import monotonic

HERE = Path(__file__).resolve().parent
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
MATHLIB = "58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf"
ANSWER = "Sumsets.Spectra.spectrum_results"
EXAMPLE_ANSWER = "Sumsets.Spectra.IntegerFamily.Intervals.example_results"
SWEEP_ANSWER = "Sumsets.Spectra.IntegerFamily.Certificates.degree_table"


def cache():
    modules = set()
    for path in HERE.glob("*.lean"):
        modules.update(re.findall(r"^(?:public )?import (Mathlib\.\S+)", path.read_text(), re.M))
    run(["lake", "exe", "cache", "get", *sorted(modules)], cwd=HERE, check=True)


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


def check_reports(audit, report, answer):
    # Lean can wrap the axiom list of a long declaration over two lines.
    report = re.sub(r",\n\s+", ", ", report)
    names = [line.split()[-1] for line in audit.read_text().splitlines()
             if line.startswith("#print axioms ")]
    smaller = {
        "Sumsets.Spectra.IntegerFamily.Certificates.join": AXIOMS[:2],
        "Sumsets.Spectra.IntegerFamily.Certificates.controls": AXIOMS[:2],
    } if answer == SWEEP_ANSWER else {
        "Sumsets.Spectra.IntegerFamily.Intervals.survivors_left": AXIOMS[:2],
        "Sumsets.Spectra.IntegerFamily.Intervals.survivors_right": AXIOMS[:2],
    } if answer == EXAMPLE_ANSWER else {
        "Sumsets.Spectra.Degrees.between_squares": [],
        "Sumsets.Spectra.IntegerFamily.Distribution.seven_formula": ["propext", "Quot.sound"],
        "Sumsets.Spectra.IntegerFamily.Distribution.bound_next": ["propext"],
        "Sumsets.Spectra.IntegerFamily.Progression.recurrence": ["propext", "Quot.sound"],
    }
    if not smaller.keys() <= set(names) or len(set(names)) != len(names):
        raise RuntimeError("Missing or duplicate audit targets")
    expected = [
        f"'{name}' does not depend on any axioms"
        if not smaller.get(name, AXIOMS)
        else f"'{name}' depends on axioms: [{', '.join(smaller.get(name, AXIOMS))}]"
        for name in names
    ]
    lines = [s for s in report.splitlines()
             if " depends on axioms:" in s or " does not depend on any axioms" in s]
    if answer not in names or sorted(lines) != sorted(expected):
        raise RuntimeError("Unexpected or missing axiom reports")
    print(f"{len(names)} exact axiom reports including {answer}", flush=True)
    return names


def verify(work, args):
    prepare(work)
    if args.sweep:
        group, answer, report_name = "Sweep", SWEEP_ANSWER, "sweep.txt"
    elif args.examples:
        group, answer, report_name = "Examples", EXAMPLE_ANSWER, "examples.txt"
    else:
        group, answer, report_name = "Spectrum", ANSWER, "audit.txt"
    entry, audit = group + "Summary", group + "Audit.lean"
    reference = HERE / report_name
    replay = sorted(p.stem for p in HERE.glob(group + "*.lean") if p.name != audit)

    def check(*argv, stdout=None):
        start = monotonic()
        proc = run(argv, cwd=work, check=True, stdout=stdout)
        print(" ".join(map(str, argv)), f"({monotonic()-start:.2f} s)", flush=True)
        return proc

    check("lean", "--version")
    check("lake", "--wfail", "build", "+" + entry)
    with (work / "audit.txt").open("wb") as out:
        check("lake", "env", "lean", "-DwarningAsError=true", audit, stdout=out)
    report = (work / "audit.txt").read_text()
    if report.split() != reference.read_text().split():
        raise RuntimeError("The generated statement or axiom report differs from the saved transcript")
    print(report, flush=True)
    names = check_reports(work / audit, report, answer)
    if args.lean_only:
        return

    # LeanChecker scans the whole dependency tree for each CLI prefix.
    # Call its per-module routine on the exact local names instead. Keep
    # this driver separate from the proof and check that every call ran.
    for start in range(0, len(replay), 16):
        batch = replay[start:start+16]
        driver = work / "ReplayBatch.lean"
        driver.write_text(
            "import LeanChecker\n#eval do\n"
            f"  for name in {dumps(batch)} do\n"
            "    replayFromImports name.toName\n"
            '    IO.println ("replayed " ++ name)\n'
        )
        result = run(["lake", "env", "lean", "-DwarningAsError=true", driver.name],
                     cwd=work, capture_output=True, text=True)
        if result.returncode or result.stdout.splitlines() != ["replayed " + n for n in batch]:
            raise RuntimeError(f"Failed module replay\n{result.stdout}{result.stderr}")
        print(result.stdout, end="", flush=True)
    proof = work / "proof.ndjson"
    with proof.open("wb") as out:
        check("lake", "env", "leanexport", entry, "--", *names, stdout=out)
    print(f"Exported {len(names)} targets in {proof.stat().st_size:,} bytes", flush=True)
    check("lake", "env", "leanchecker", "--from-export", proof.name)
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
    if not (HERE / "SumsetQuestion.lean").is_file():
        cli.error("First assemble the proof with assemble.py. See README.md.")
    target = cli.add_mutually_exclusive_group()
    target.add_argument("--examples", action="store_true",
                        help="Check the rational bounds, Figure 1 and the table of integer ranges")
    target.add_argument("--sweep", action="store_true",
                        help="Check the exact degree and rationality for every integer in §12")
    modes = cli.add_mutually_exclusive_group()
    modes.add_argument("--cache", action="store_true", help="Fetch dependencies only")
    modes.add_argument("--lean-only", action="store_true", help="Build and audit without replay")
    modes.add_argument("--export", type=Path, help="Keep the checked export at a new path")
    opts = cli.parse_args()
    if opts.cache:
        cache()
    else:
        with TemporaryDirectory(prefix="spectra-") as tmp:
            verify(Path(tmp), opts)
