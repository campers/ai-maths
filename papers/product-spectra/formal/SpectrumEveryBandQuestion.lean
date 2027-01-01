module

public import SpectrumExactQuestion

/-! An arithmetic progression of degrees exactly twice the index, without exceptional parameters. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Progression

/-- One residue class at every dyadic index k ≥ 1. -/
@[expose] def progression (N m : ℕ) : Prop :=
  N % 880 = 334 ∧ 2*(414/95:ℝ)^m < qOf N ∧ qOf N ≤ 3*(414/95:ℝ)^m

@[expose] def EveryBand : Prop :=
  (∀ k N : ℕ, 1 ≤ k → progression N (2^k) → exponent N = 2*2^k) ∧
    ∀ m i : ℕ, (i:ℝ) ≤ 8*(414/95:ℝ)^m →
      progression (334+880*(⌈19*(414/95:ℝ)^m⌉₊+i)) m

end Sumsets.Spectra.IntegerFamily.Progression
