module

public import SpectrumTestQuestion

/-! Proposition 6. A point and infinitely many separated intervals, with all pairs feasible in the gaps. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Bands
open Sumsets.Spectra.Many


/-- The affine section in c = 1/t, in the original one-variable problem. -/
@[expose] def triple (c : ℝ) : Set ℝ :=
  {z ∈ Exact 7 | f z 1 = 2/3 ∧ f z 3 = c/2 ∧ f z 4 = c/3}

@[expose] def pairs (c : ℝ) : Prop :=
  (two 6 1 3 (2/3) (c/2)).Nonempty ∧ (two 6 1 4 (2/3) (c/3)).Nonempty ∧
    (two 6 3 4 (c/2) (c/3)).Nonempty

@[expose] def band (t : ℝ) : Prop :=
  t = 5/4 ∨ ∃ k : ℕ, 1 ≤ k ∧ (3:ℝ)^k ≤ t ∧ t ≤ (13*3^k-3)/8

@[expose] def SectionFormula : Prop :=
  ∀ t : ℝ, 0 < t →
    (pairs (1/t) ↔ 5/4 ≤ t) ∧ ((triple (1/t)).Nonempty ↔ band t)

@[expose] def Separated : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    (triple (1/(3^k))).Nonempty ∧
    (triple (1/(3^(k+1)))).Nonempty ∧
    ∀ t : ℝ, (13*3^k-3)/8 < t → t < 3^(k+1) →
      pairs (1/t) ∧ ¬ (triple (1/t)).Nonempty

end Sumsets.Spectra.Bands
