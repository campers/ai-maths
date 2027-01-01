module

public import SpectrumHilbertQuestion

/-! The exceptional set and the restricted limit in the final assertion of Theorem 2. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Distribution
open Polynomial

/-- A degree drop at any certified index of the annihilating polynomial. -/
@[expose] def drops (N : ℕ) : Prop :=
  66822 ≤ N ∧
  let c : ℚ := 36/((N:ℚ)-6)
  ∃ (m : ℕ) (a b r : ℚ), 1 ≤ m ∧ branches a b r c m ∧
    (414/95:ℝ)^m ≤ N ∧ (N:ℝ) ≤ 500000*(414/95:ℝ)^m ∧
    aeval (variableZ (dim N)) (equation a b r c m) = 0 ∧ exponent N ≠ 2*m

@[expose] def exceptions (Y : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 Y).filter drops

/-- The order in (26) with one constant independent of Y. -/
@[expose] def Count : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ Y : ℕ, 2 ≤ Y →
    ((exceptions Y).card:ℝ) ≤ B*Real.sqrt Y*(Real.log Y)^4

@[expose] def Density : Prop :=
  Tendsto (fun Y : ℕ => ((exceptions Y).card:ℝ)/Y) atTop (𝓝 0) ∧
  Tendsto (fun N : ℕ => (exponent N:ℝ)/Real.log N)
    (atTop ⊓ 𝓟 {N : ℕ | ¬drops N}) (𝓝 (2/Real.log (414/95)))

/-- The final assertion requires a separate analytic input and zeta hypothesis. -/
@[expose] def Conditional : Prop :=
  Hilbert → (∀ d : ℕ, boundedGRH d) → Count ∧ Density

end Sumsets.Spectra.IntegerFamily.Distribution
