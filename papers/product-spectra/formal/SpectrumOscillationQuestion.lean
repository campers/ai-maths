module

public import SpectrumWidthQuestion

/-! The exact range of limiting multipliers in the dimension power law. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Intervals
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

/-- Relative size of the error in the power law of Theorem 2. -/
@[expose] def normalizedGap (N : ℝ) := (second.D-dim N)*N^gamma

@[expose] def lowLimit : ℝ := kappa*(8352*L₀)^gamma

@[expose] def limits : Set ℝ :=
  {v | ∃ s : ℕ → ℕ, StrictMono s ∧ Tendsto (fun n => normalizedGap (s n)) atTop (𝓝 v)}

/-- All subsequential limits already occur at integer partner exponents. -/
@[expose] def Oscillation : Prop :=
  0 < lowLimit ∧ lowLimit < rho*lowLimit ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
      lowLimit-ε < normalizedGap x ∧ normalizedGap x < rho*lowLimit+ε) ∧
    limits = Icc lowLimit (rho*lowLimit)

end Sumsets.Spectra.IntegerFamily.Intervals
