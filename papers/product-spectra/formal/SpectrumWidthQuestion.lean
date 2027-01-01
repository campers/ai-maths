module

public import SpectrumIntervalQuestion

/-! The asymptotic widths of the two intervals, including the constant correction. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Intervals
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

/-- Constants in §9, written in terms of the two fixed points at D. -/
@[expose] def peak : ℝ := 4415/689
@[expose] def separation : ℝ := peak-second.u
@[expose] def alpha : ℝ := 7/4*(second.u-3)-1
@[expose] def eta : ℝ := alpha/separation
@[expose] def L₀ : ℝ := separation/(peak-5)
@[expose] def z₀ : ℝ := L₀*(5-second.u)/(2-second.σ+eta)
@[expose] def kappa : ℝ := second.D^2*z₀
@[expose] def beta : ℝ := z₀*eta/(second.u-3)
@[expose] def correction : ℝ := z₀*(((1-L₀)*(7/4+eta)-(2-second.σ))/(peak-5))
@[expose] def offset : ℝ := 6+36*(1+4/(2-6*second.D))/(peak-5)
@[expose] def slope : ℝ := 8352*second.ell*L₀*beta*(1-1/rho)
@[expose] def intercept : ℝ := 8352*second.ell*((correction-L₀*beta)/rho-correction)

@[expose] def scale (n : ℕ) := (second.ell/rho)^n
@[expose] def profile (n : ℕ) :=
  second.ell^n*L₀+scale n*(correction-L₀*beta*n)
@[expose] def width (n : ℕ) := start (n+1)-finish n
@[expose] def prediction (n : ℕ) := scale n*(slope*n+intercept)

/-- The two endpoint expansions have the same additive limit. -/
@[expose] def EndpointLaw : Prop :=
  ∀ a ∈ Icc 1 second.ell,
    Tendsto (fun n => rho^n*(second.D-dim (endpoint n a))) atTop (𝓝 kappa) ∧
    Tendsto (fun n => endpoint n a-8352*a*profile n) atTop (𝓝 offset)

/-- Before rounding, the error in the transition width tends to zero in absolute units. -/
@[expose] def WidthLaw : Prop :=
  0 < slope ∧ intercept/slope = 23402282949/9391107671 ∧
    Tendsto (fun n => (finish n-start n)/second.ell^n) atTop (𝓝 (8352*L₀*(second.ell-1))) ∧
    Tendsto (fun n => width n-prediction n) atTop (𝓝 0) ∧
    Tendsto width atTop atTop

end Sumsets.Spectra.IntegerFamily.Intervals
