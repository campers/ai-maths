module

public import SpectrumProfileRates

/-! The common additive term at the two endpoints comes from the terminal jump. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Intervals
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {a : ℝ}

variable (ha : a ∈ Icc 1 second.ell)
include ha

omit ha in
theorem scale_move (n : ℕ) (d : ℝ) :
    scale n * scaled d n = second.ell^n * invDiff d := by
  have h := (pow_pos rho_pos n).ne'
  rw [scale,div_pow,scaled]
  field_simp

omit ha in
theorem profile_error (n : ℕ) (d : ℝ) :
    second.ell^n*leftBase d^n*(L₀+invDiff d*adjust d)-profile n =
      L₀*(second.ell^n*((1 + -(invDiff d*H d/(second.u-3)))^n-1-
        n * -(invDiff d*H d/(second.u-3)))) +
      scale n*(leftBase d^n*scaled d n*adjust d-correction) -
      L₀*(speed n*(scaled d n*H d/(second.u-3)-beta)) := by
  have h := (pow_pos rho_pos n).ne'
  simp only [speed,profile,scale,div_pow,scaled,leftBase,sub_eq_add_neg]
  field_simp
  ring

theorem profile_limit :
    Tendsto (fun n : ℕ =>
      second.ell^n*leftBase (rate a n)^n*(L₀+invDiff (rate a n)*adjust (rate a n))-profile n)
      atTop (𝓝 0) := by
  have hg := (((left_decay ha).remainder.const_mul L₀).add
    (correction_rapid ha).unweight).sub ((beta_rapid ha).bound.const_mul L₀)
  rw [mul_zero,add_zero,sub_zero] at hg
  exact hg.congr' (Eventually.of_forall fun n => (profile_error n (rate a n)).symm)

theorem endpoint_limit :
    Tendsto (fun n : ℕ => endpoint n a-8352*a*profile n) atTop (𝓝 offset) := by
  have h₁ := (profile_limit ha).const_mul (8352*a)
  have h₂ := ((end_ratio_limit ha).const_mul 36).div
    ((big_rapid ha).tends.sub_const 5) (by norm_num [peak])
  have ht := (h₁.const_add 6).add h₂
  rw [mul_zero,add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [chosen ha] with n hn
  simp only [Pi.div_apply,rate]
  conv_rhs => rw [exact_endpoint hn]
  ring

omit ha in
theorem endpoint_law : EndpointLaw := fun _ h => ⟨gap_limit h,endpoint_limit h⟩

end Sumsets.Spectra.IntegerFamily.Intervals
