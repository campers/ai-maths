module

public import SpectrumEndpointBounds

/-! Moving fixed points and their powers approach the limiting values at the required speed. -/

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
theorem response_at : ContinuousAt response 0 ∧ response 0 = eta := by
  have h := sep_pos
  unfold response
  constructor
  · apply continuousAt_const.div
    · fun_prop
    simp only [mul_zero,add_zero,Real.sqrt_sq h.le]
    positivity
  simp only [mul_zero,add_zero,Real.sqrt_sq h.le,eta]
  field_simp
  ring

theorem H_rapid : Rapid (fun n => H (rate a n)) eta := by
  have ht : Tendsto (fun n => H (rate a n)) atTop (𝓝 eta) := by
    rw [← response_at.2]
    exact response_at.1.tendsto.comp (inv_decay ha).rapid.tends
  have hu := ((ht.neg).mul (ht.const_add (7/4))).div_const separation
  have hv := ((inv_decay ha).mul hu).rapid
  have hg := hv.add (rapid_const eta)
  rw [zero_add] at hg
  apply hg.congr
  filter_upwards [chosen ha] with n hn
  have h := hn.2.1
  exact (sub_eq_iff_eq_add.mp (response_shift (move (parameters h).1 h.hi).1.le)).symm

theorem small_rapid : Rapid (fun n => small (rate a n)) second.u := by
  simpa only [small,zero_mul,sub_zero] using
    (rapid_const second.u).sub ((inv_decay ha).rapid.mul (H_rapid ha))

theorem big_rapid : Rapid (fun n => big (rate a n)) peak := by
  simpa only [big,zero_mul,add_zero] using
    (rapid_const peak).add ((inv_decay ha).rapid.mul ((rapid_const (7/4)).add (H_rapid ha)))

theorem head_rapid : Rapid (fun n => second.T (rate a n) 1 0) second.u := by
  have ht := (rapid_const second.u).add
    ((rapid_const (2-second.σ)).mul (inv_decay ha).rapid)
  rw [mul_zero,add_zero] at ht
  apply ht.congr
  filter_upwards [chosen ha] with n hn
  exact (initial_diff hn.2.1.dp).symm

theorem left_decay : Decays (fun n => -(invDiff (rate a n)*H (rate a n)/(second.u-3))) := by
  simpa only [mul_neg_one] using
    ((((inv_decay ha).mul (H_rapid ha).tends).div (second.u-3)).const (-1))

theorem left_power : Rapid (fun n => leftBase (rate a n)^n) 1 := by
  simpa only [leftBase,sub_eq_add_neg] using (left_decay ha).power

theorem right_power : Rapid (fun n => rightBase (rate a n)^n) 1 :=
  (((inv_decay ha).mul ((H_rapid ha).tends.const_add (7/4))).div (peak-3)).power

theorem adjust_rapid : Rapid (fun n => adjust (rate a n))
    (((1-L₀)*(7/4+eta)-(2-second.σ))/(peak-5)) :=
  (((rapid_const (1-L₀)).mul ((rapid_const (7/4)).add (H_rapid ha))).sub
    (rapid_const (2-second.σ))).div ((big_rapid ha).sub (rapid_const 5))
      (by norm_num [peak])

end Sumsets.Spectra.IntegerFamily.Intervals
