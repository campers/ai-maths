module

public import SpectrumWidthQuestion

/-! The rounding error for the number of integer partners in the open interval. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Intervals
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

/-- Exactly the natural numbers strictly between the two thresholds. -/
@[expose] def inside (n : ℕ) : Finset ℕ :=
  Finset.Ico (⌊finish n⌋₊+1) ⌈start (n+1)⌉₊

/-- Rounding the endpoints may change the count by one, even for exact endpoints. -/
@[expose] def WidthCount : Prop :=
  (∀ n : ℕ, 2 ≤ n → (∀ N : ℕ, N ∈ inside n ↔
    finish n < (N:ℝ) ∧ (N:ℝ) < start (n+1)) ∧
    |((inside n).card:ℝ)-width n| ≤ 1) ∧
  (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, |((inside n).card:ℝ)-prediction n| ≤ 1+ε) ∧
  Tendsto (fun n => (inside n).card) atTop atTop

end Sumsets.Spectra.IntegerFamily.Intervals
