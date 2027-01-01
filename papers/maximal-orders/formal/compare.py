"""Compare a checked solution export with an isolated statement and a changed control.

The temporary challenge asks the comparator to justify a single axiom.
It is never an input to the proof build. No proof file enters this build.
"""

from argparse import ArgumentParser
from pathlib import Path
from shutil import copyfile
from subprocess import run
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
QUESTION = "ComparisonQuestion"
TARGET = "Nicolas.answer_comparison"
TYPE = "Nicolas.Attained ∧ Nicolas.Ratio ∧ Nicolas.Sums"
CONTROL = ("((x - 1) / log x)", "(x / log x)")


def compare(work, solution, changed):
    for name in ("lean-toolchain", "lake-manifest.json", "OrderQuestions.lean", QUESTION + ".lean"):
        copyfile(HERE / name, work / name)
    packages = (HERE / ".lake/packages").resolve(strict=True)
    (work / ".lake").mkdir()
    (work / ".lake/packages").symlink_to(packages, target_is_directory=True)
    header = (HERE / "lakefile.toml").read_text().split("[[lean_lib]]")[0]
    header = header.replace('["MaximalOrders"]', '["Statement"]')
    (work / "lakefile.toml").write_text(
        header + '[[lean_lib]]\nname = "Statement"\n'
        f'roots = ["OrderQuestions", "{QUESTION}", "Statement"]\n'
    )
    if changed:
        q = work / (QUESTION + ".lean")
        text = q.read_text()
        if text.count(CONTROL[0]) != 1:
            raise RuntimeError("Cannot identify the unique control substitution")
        q.write_text(text.replace(*CONTROL))

    # The named axiom is a question for the comparator, never a proof premise.
    (work / "Statement.lean").write_text(f"import {QUESTION}\naxiom {TARGET} : {TYPE}\n")
    run(["lake", "--wfail", "build", "+Statement"], cwd=work, check=True)
    challenge = work / "statement.ndjson"
    with challenge.open("wb") as out:
        run(["lake", "env", "leanexport", "Statement", "--", TARGET],
            cwd=work, stdout=out, check=True)
    for tool in ("con-ron", "con-leche"):
        cmd = ["lake", "env", tool, "--verified", "--jobs=5", "--compare", challenge, solution]
        result = run(cmd, cwd=work, capture_output=True, text=True)
        report = result.stdout + result.stderr
        if changed:
            if result.returncode == 0 or f"axiom {TARGET} is not justified" not in report:
                raise RuntimeError(f"Expected rejection of the changed question\n{report}")
            print(tool, "rejected the substitution", *CONTROL, flush=True)
        else:
            if result.returncode != 0 or f"axiom {TARGET} justified by the solution" not in report:
                raise RuntimeError(f"Failed to justify the question\n{report}")
            print(tool, "justified", TARGET, flush=True)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("solution", type=Path, help="File written by formal/verify.py --export")
    args = cli.parse_args()
    solution = args.solution.resolve(strict=True)
    for changed in (False, True):
        with TemporaryDirectory(prefix="question-") as directory:
            compare(Path(directory), solution, changed)
