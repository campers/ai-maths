module

public import SpectrumSharpQuestion

/-! Full degree on an explicit arithmetic progression at three quarters of the dyadic indices. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Progression

/-- Indices with no possible complementary factor in the test modulo five. -/
@[expose] def admissible (k : ℕ) : Prop :=
  1 ≤ k ∧ k % 12 ≠ 4 ∧ k % 12 ≠ 7 ∧ k % 12 ≠ 10

/-- A subinterval contained in the full branch and an explicit class of integers. -/
@[expose] def selected (N m : ℕ) : Prop :=
  N % 80 = 14 ∧ 2*(414/95:ℝ)^m < qOf N ∧ qOf N ≤ 3*(414/95:ℝ)^m

/-- A progression of full degrees with no exceptional terms. -/
@[expose] def ExactBands : Prop :=
  (∀ k N : ℕ, admissible k → selected N (2^k) → exponent N = 2*2^k) ∧
    ∀ m i : ℕ, (i:ℝ) ≤ 100*(414/95:ℝ)^m →
      selected (14+80*(⌈209*(414/95:ℝ)^m⌉₊+i)) m

end Sumsets.Spectra.IntegerFamily.Progression
