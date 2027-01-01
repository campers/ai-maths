module

public import SpectrumWidthCountQuestion

/-! Integer partners in the open transitions from the second index onwards. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Intervals
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

/-- Count an integer once, and omit the possible initial transition at m=1. -/
@[expose] def transitions (Y : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 Y).filter (fun N => ∃ n : ℕ, 2 ≤ n ∧ N ∈ inside n)

@[expose] def order (Y : ℝ) := Y^(1-gamma)*Real.log Y

/-- The number of integer partners in the short intervals has zero density but grows
like a positive power of the cutoff times its logarithm. -/
@[expose] def TransitionCount : Prop :=
  (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ Y : ℕ in atTop,
    c*order Y ≤ (transitions Y).card ∧ ((transitions Y).card:ℝ) ≤ C*order Y) ∧
  Tendsto (fun Y : ℕ => ((transitions Y).card:ℝ)/Y) atTop (𝓝 0)

end Sumsets.Spectra.IntegerFamily.Intervals
