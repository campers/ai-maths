module

public import SpectrumBandQuestion

/-! The full real three-coordinate spectrum at fixed ordinary exponent seven. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Bands
open Sumsets.Spectra.Many


/-- Finite Boolean combinations of weak polynomial inequalities with real coefficients.
Negation supplies strict inequalities, finite intersections supply equalities. -/
inductive Semialgebraic {ι : Type} : Set (ι → ℝ) → Prop
  | atom (p : MvPolynomial ι ℝ) : Semialgebraic {u | 0 ≤ MvPolynomial.eval u p}
  | inter {S T} : Semialgebraic S → Semialgebraic T → Semialgebraic (S ∩ T)
  | compl {S} : Semialgebraic S → Semialgebraic Sᶜ

@[expose] def region : Set (Fin 3 → ℝ) :=
  {u | ∃ z ∈ Exact 7, f z 1 = u 0 ∧ f z 3 = u 1 ∧ f z 4 = u 2}

@[expose] def Gaps : Prop :=
  SectionFormula ∧ Separated ∧ ¬ Semialgebraic region

end Sumsets.Spectra.Bands
