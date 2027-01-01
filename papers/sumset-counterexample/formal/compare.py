"""Compare a checked solution export with an isolated statement and controls.

The temporary challenge asks the comparator to justify a single axiom.
It is never an input to the proof build. No proof file enters this build.
"""

from argparse import ArgumentParser
from pathlib import Path
from shutil import copyfile
from subprocess import run
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
QUESTIONS = ("SumsetQuestion", "SumsetCriterion")
TARGET = "Sumsets.complete_result"
TYPE = ("Sumsets.Agreement ∧ Sumsets.Matching ∧ Sumsets.Family ∧ Sumsets.Spectrum ∧ "
        "Sumsets.Bounds ∧ ¬Sumsets.FiniteConjecture ∧ Sumsets.Membership ∧ "
        "Sumsets.Classification ∧ Sumsets.CommonSumset ∧ Sumsets.ThreeSummands")
CONTROLS = [
    ("IsLUB (RationalOrders x) r", "r ∈ RationalOrders x"),
    ("∃ p : ℤ, |z - (p : ℝ) / q|", "∃ p : ℕ, |z - (p : ℝ) / q|"),
    ("r * (w-r + θ*r) < (w-r)*s", "r * (w-r + θ*r) ≤ (w-r)*s"),
    ("(2*θ-w)/(θ-1)/w", "(θ-w)/(θ-1)/w"),
    ("a*Real.sqrt (2*r)", "a*Real.sqrt r"),
    ("∀ᶠ P : ℝ in atTop", "∃ᶠ P : ℝ in atTop"),
    ("(P*q.den)^t", "(P+q.den)^t"),
    ("s ≤ r*(r+1)", "s ≤ r*(r+2)"),
    ("μH[2/r] ((Exact r + {x | Liouville x})ᶜ) = 0",
     "μH[2/r] ((Exact r + {x | Liouville x})ᶜ) = ∞"),
    ("∀ A B : Set ℝ, ExponentClass A → ExponentClass B → z ∈ A + B",
     "∃ A B : Set ℝ, ExponentClass A ∧ ExponentClass B ∧ z ∈ A + B"),
    ("MeasureTheory.volume (UniversalSumsᶜ) = 0", "MeasureTheory.volume UniversalSums = 0"),
    ("A + B + C = univ", "A + B + C = ∅"),
]


def compare(work, solution, control):
    for name in ("lean-toolchain", "lake-manifest.json", *(q + ".lean" for q in QUESTIONS)):
        copyfile(HERE / name, work / name)
    packages = (HERE / ".lake/packages").resolve(strict=True)
    (work / ".lake").mkdir()
    (work / ".lake/packages").symlink_to(packages, target_is_directory=True)
    header = (HERE / "lakefile.toml").read_text().split("[[lean_lib]]")[0]
    header = header.replace('["Sumsets"]', '["Statement"]')
    (work / "lakefile.toml").write_text(
        header + '[[lean_lib]]\nname = "Statement"\n'
        'roots = ["SumsetQuestion", "SumsetCriterion", "Statement"]\n'
    )
    if control:
        files = [work / (q + ".lean") for q in QUESTIONS]
        if sum(q.read_text().count(control[0]) for q in files) != 1:
            raise RuntimeError("Cannot identify the unique control substitution")
        for q in files:
            text = q.read_text()
            if control[0] in text:
                q.write_text(text.replace(*control))

    # The named axiom is a question for the comparator, never a proof premise.
    (work / "Statement.lean").write_text(f"import SumsetCriterion\naxiom {TARGET} : {TYPE}\n")
    run(["lake", "--wfail", "build", "+Statement"], cwd=work, check=True)
    challenge = work / "statement.ndjson"
    with challenge.open("wb") as out:
        run(["lake", "env", "leanexport", "Statement", "--", TARGET],
            cwd=work, stdout=out, check=True)
    for tool in ("con-ron", "con-leche"):
        cmd = ["lake", "env", tool, "--verified", "--jobs=5", "--compare", challenge, solution]
        result = run(cmd, cwd=work, capture_output=True, text=True)
        report = result.stdout + result.stderr
        if control:
            if result.returncode == 0 or f"axiom {TARGET} is not justified" not in report:
                raise RuntimeError(f"Expected rejection of the modified question\n{report}")
            print(tool, "rejected the substitution", " → ".join(control), flush=True)
        else:
            if result.returncode != 0 or f"axiom {TARGET} justified by the solution" not in report:
                raise RuntimeError(f"Failed to justify the question\n{report}")
            print(tool, "justified", TARGET, flush=True)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("solution", type=Path, help="File written by formal/verify.py --export")
    args = cli.parse_args()
    solution = args.solution.resolve(strict=True)
    for control in [None, *CONTROLS]:
        with TemporaryDirectory(prefix="question-") as directory:
            compare(Path(directory), solution, control)
