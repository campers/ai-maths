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
QUESTIONS = ("SumsetQuestion", "SumsetCriterion", "ProductQuestion",
             "ProductTargetQuestion", "ProductFibreQuestion", "ProductPackingQuestion",
             "ProductProfileQuestion", "ProductRateQuestion",
             "ProductRowsQuestion", "ProductChordQuestion", "ProductSharpQuestion")
TARGET = "Sumsets.product_theorems"
TYPE = ("(Agreement ∧ ProductCriterion ∧ ProductAgreement ∧ ProblemFive ∧ ProductClassification ∧ "
        "SharpFamily ∧ LocalProducts ∧ CommonProducts ∧ ThreeFactors) ∧ "
        "(ExactWindows ∧ TargetSpectrum ∧ InfiniteTargets ∧ "
        r"(∀ w : ℝ, 2 ≤ w → μH[2/w] (Exact w \ UniversalProducts) = 0)) ∧ "
        "FactorSpectrum ∧ PackingSpectrum ∧ CompactTail ∧ CompleteProfiles ∧ UniformCriterion ∧ UniformBounds ∧ "
        "RealiseLines ∧ TwoRows ∧ SevenCutoffs ∧ ChordRestriction ∧ PairOnly ∧ "
        "{x : ℝ | Liouville x} * {x : ℝ | Liouville x} = {z | z ≠ 0}")
# The separate theorem about three summands is outside this statement.
IRRELEVANT = ("A + B + C = univ", "A + B + C = ∅")
CONTROLS = [
    ("0 < d → d < 2/r →", "0 < d → d ≤ 2/r →"),
    ("∃ S : ℝ, r < S ∧ ∃ F", "∃ S : ℝ, r < S ∧ ∀ F"),
    ("r < S ∧ ∃ F : Set ℝ, IsCompact F", "r < S ∧ ∃ F : Set ℝ, IsClosed F"),
    ("∀ z ∈ F, Irrational z)", "∀ z ∈ F, ¬ Irrational z)"),
    ("ENNReal.ofReal d < dimH F", "ENNReal.ofReal d ≤ dimH F"),
    ("∀ s : ℝ, S < s → F", "∃ s : ℝ, S < s ∧ F"),
    ("F ⊆ (Exact r * Exact s)ᶜ", "F ⊆ (Exact r * Exact s)"),
    ("{x ∈ A | z / x ∈ B}", "{x ∈ A | z * x ∈ B}"),
    ("μH[d] (U n) = ∞", "μH[d] (U n) = 0"),
    ("IsClosed (K n) ∧ MeasureTheory.volume (K n) = 0",
     "IsClosed (K n) ∨ MeasureTheory.volume (K n) = 0"),
    ("MeasureTheory.volume (closure (U n))", "MeasureTheory.volume (U n)"),
    ("dimH (F ∩ Ioo a b)", "dimH (F ∪ Ioo a b)"),
    ("Ioo (x-h/2) (x+h/2)", "Ioo (x-h) (x+h)"),
    ("(↑F : Set ℝ) ⊆ A", "(↑F : Set ℝ) ⊆ Aᶜ"),
    ("0 < h x ∧ h x ≤ δ", "0 < h x ∧ h x ≤ 2*δ"),
    ("(↑F : Set ℝ).PairwiseDisjoint", "(∅ : Set ℝ).PairwiseDisjoint"),
    ("∑ x ∈ F, (h x)^d", "∑ x ∈ F, (h x)^(d+1)"),
    ("⨅ δ : ℝ, ⨅ _ : 0 < δ", "⨆ δ : ℝ, ⨅ _ : 0 < δ"),
    ("(_ : A ⊆ ⋃ n, U n), ∑' n", "(_ : A ⊆ ⋂ n, U n), ∑' n"),
    ("∑' n, pre d (U n)", "⨆ n, pre d (U n)"),
    ("_ : mass d A = 0", "_ : mass d A = ∞"),
    ("⨅ d : ℝ, ⨅ _ : 0 ≤ d", "⨅ d : ℝ, ⨅ _ : 1 ≤ d"),
    ("Packing.dimP (Factors z A B ∩ Ioo a b)", "Packing.dimP (Factors z A B ∪ Ioo a b)"),
    ("A B ∩ Ioo a b) = 1", "A B ∩ Ioo a b) = 0"),
    ("LocalSize (2/s) (Factors z (Exact r)", "LocalSize (2/r) (Factors z (Exact r)"),
    ("LocalSize 0 (Factors z {x | Liouville x} A)",
     "LocalSize 1 (Factors z {x | Liouville x} A)"),
    ("MeasureTheory.volume ((Factors z (Exact 2) (Exact 2))ᶜ) = 0",
     "MeasureTheory.volume ((Factors z (Exact 2) (Exact 2))ᶜ) = ∞"),
    ("(2*θ-w)/(θ-1)/w", "(θ-w)/(θ-1)/w"),
    ("(s-r)/r^2*(w-r)", "(s-r)/r*(w-r)"),
    ("Exact s ↔ Rate r s w ≤ w-1", "Exact s ↔ Rate r s w < w-1"),
    (r"μH[d] (Exact w \ A) = 0", r"μH[d] (Exact w \ A) = ∞"),
    ("Dense (UniversalProducts ∩ {z | Liouville z})",
     "Dense (UniversalProducts ∩ {z | ¬ Liouville z})"),
    ("z ∈ Exact r * Exact s ↔ s ≤ r*(r+1)", "z ∈ Exact r * Exact s ↔ s < r*(r+1)"),
    ("1 ≤ C ∧ μH[D w θ] (Exact w", "1 > C ∧ μH[D w θ] (Exact w"),
    ("IsLUB (RationalOrders x) r", "r ∈ RationalOrders x"),
    ("∀ᶠ P : ℝ in atTop", "∃ᶠ P : ℝ in atTop"),
    ("(P*q.den)^t", "(P+q.den)^t"),
    ("t*(1+K) < s", "t*(1+K) ≤ s"),
    ("a*Real.sqrt (2*r)", "a*Real.sqrt r"),
    (r"A * B = (A + B) \ {0}", "A * B = A + B"),
    ("Exact r * Exact s = Low r * High s", "Exact r * Exact s = High s * High s"),
    ("∀ u : ℝ, 2 ≤ u → u ≤ r → Exact u ⊆ A * B", "∀ u : ℝ, 2 ≤ u → r ≤ u → Exact u ⊆ A * B"),
    ("dimH ((A * B)ᶜ) ≤ ENNReal.ofReal (2/r)", "dimH ((A * B)ᶜ) ≤ ENNReal.ofReal (1/r)"),
    ("μH[2/r] ((A * B)ᶜ) = 0", "μH[2/r] ((A * B)ᶜ) = ∞"),
    ("∀ a b : ℝ, r ≤ a → r ≤ b → z ∈ Exact a * Exact b",
     "∃ a b : ℝ, r ≤ a ∧ r ≤ b ∧ z ∈ Exact a * Exact b"),
    ("Filter.atTop (nhds (ENNReal.ofReal (2/r)))", "Filter.atTop (nhds (ENNReal.ofReal (1/r)))"),
    ("dimH ((Exact r * Exact s)ᶜ) < ENNReal.ofReal (2/r)",
     "dimH ((Exact r * Exact s)ᶜ) ≤ ENNReal.ofReal (2/r)"),
    ("s ≤ r*(r+1) → Exact r *", "s ≤ r*(r+2) → Exact r *"),
    ("μH[2/r] ((Exact r * {x | Liouville x})ᶜ) = 0",
     "μH[2/r] ((Exact r * {x | Liouville x})ᶜ) = ∞"),
    ("∃ f : (ℕ → Bool) → ℝ, Function.Injective f", "∃ f : (ℕ → Bool) → ℝ, ¬ Function.Injective f"),
    ("f ω ∈ Ioo a b", "f ω ∈ Ioo b a"),
    ("z / f ω ∈ B", "z * f ω ∈ B"),
    ("∀ A B : Set ℝ, ExponentClass A → ExponentClass B → z ∈ A * B",
     "∃ A B : Set ℝ, ExponentClass A ∧ ExponentClass B ∧ z ∈ A * B"),
    ("Rate r s w ≤ θ)) ∧", "Rate r s w < θ)) ∧"),
    ("w-1 ≤ θ → ProfileSize", "w ≤ θ → ProfileSize"),
    ("ProfileSize w θ (LastPair r w θ)", "ProfileSize w θ (LastPair r w (θ+1))"),
    ("LargeAt (D w θ) A", "LargeAt (D w θ + 1) A"),
    ("(q.den : ℝ) < X ∧ |z-(q:ℝ)|", "(q.den : ℝ) ≤ X ∧ |z-(q:ℝ)|"),
    ("sSup (UniformOrders z r)", "sInf (UniformOrders z r)"),
    ("(s-r)*uniformOrder z r ≤ r^2", "(s-r)*uniformOrder z r < r^2"),
    ("(1-uniformOrder z t)/(t-1)", "(1-uniformOrder z t)/t"),
    ("uniformOrder z t/(w-t)", "uniformOrder z t/(w-r)"),
    ("max 0 ((v-r)/θ)", "max 0 ((v+r)/θ)"),
    ("2 ≤ v → v ≤ w → 1 < θ", "2 ≤ v → v < w → 1 < θ"),
    ("a ≤ 1 → ∃ z : ℝ, Liouville z", "a < 1 → ∃ z : ℝ, Liouville z"),
    ("0 ≤ a ∧ a ≤ (w-r)/(w-1)", "0 < a ∧ a ≤ (w-r)/(w-1)"),
    ("b/(w-t) ≤ a/(w-r)", "b/(w-t) < a/(w-r)"),
    ("0 ≤ b ∧ b ≤ a ∧ a ≤ 1", "0 ≤ b ∧ b < a ∧ a ≤ 1"),
    ("273/16 ≤ u ∧ u ≤ 18", "273/16 ≤ u ∧ u < 18"),
    ("uniformOrder z s * (t-r) <", "uniformOrder z s * (t-r) ≤"),
    ("uniformOrder z t * (w-1) * (r-1)", "uniformOrder z t * w * (r-1)"),
    ("¬∃ z ∈ Exact 7", "∃ z ∈ Exact 7"),
    ("A * B * C = {z | z ≠ 0}", "A * B * C = univ"),
]


def compare(work, solution, control):
    for name in ("lean-toolchain", "lake-manifest.json", *(q + ".lean" for q in QUESTIONS)):
        copyfile(HERE / name, work / name)
    packages = (HERE / ".lake/packages").resolve(strict=True)
    (work / ".lake").mkdir()
    (work / ".lake/packages").symlink_to(packages, target_is_directory=True)
    header = (HERE / "lakefile.toml").read_text().split("[[lean_lib]]")[0]
    header = header.replace('["ProductSummary"]', '["Statement"]')
    (work / "lakefile.toml").write_text(
        header + '[[lean_lib]]\nname = "Statement"\n'
        'roots = ["SumsetQuestion", "SumsetCriterion", "ProductQuestion", "ProductTargetQuestion", "ProductFibreQuestion", "ProductPackingQuestion", "ProductProfileQuestion", "ProductRateQuestion", "ProductRowsQuestion", "ProductChordQuestion", "ProductSharpQuestion", "Statement"]\n'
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
    (work / "Statement.lean").write_text(
        "import ProductProfileQuestion\nimport ProductPackingQuestion\nimport ProductRowsQuestion\nimport ProductChordQuestion\nimport ProductSharpQuestion\n"
        "open Set Sumsets\nopen scoped Pointwise ENNReal MeasureTheory\n"
        f"axiom {TARGET} : {TYPE}\n"
    )
    run(["lake", "--wfail", "build", "+Statement"], cwd=work, check=True)
    challenge = work / "statement.ndjson"
    with challenge.open("wb") as out:
        run(["lake", "env", "leanexport", "Statement", "--", TARGET],
            cwd=work, stdout=out, check=True)
    for tool in ("con-ron", "con-leche"):
        cmd = ["lake", "env", tool, "--verified", "--jobs=5", "--compare", challenge, solution]
        result = run(cmd, cwd=work, capture_output=True, text=True)
        report = result.stdout + result.stderr
        if control and control != IRRELEVANT:
            if result.returncode == 0 or f"axiom {TARGET} is not justified" not in report:
                raise RuntimeError(f"Expected rejection of the modified question\n{report}")
            print(tool, "rejected the substitution", " → ".join(control), flush=True)
        else:
            if result.returncode != 0 or f"axiom {TARGET} justified by the solution" not in report:
                raise RuntimeError(f"Failed to justify the question\n{report}")
            case = "with unused triple sum statement altered" if control else "as written"
            print(tool, "justified", TARGET, case, flush=True)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    if not (HERE / "SumsetQuestion.lean").is_file():
        cli.error("Missing sumset dependencies. Extract the complete project.")
    cli.add_argument("solution", type=Path, help="File written by verify.py --export")
    args = cli.parse_args()
    solution = args.solution.resolve(strict=True)
    for control in [None, IRRELEVANT, *CONTROLS]:
        with TemporaryDirectory(prefix="question-") as directory:
            compare(Path(directory), solution, control)
