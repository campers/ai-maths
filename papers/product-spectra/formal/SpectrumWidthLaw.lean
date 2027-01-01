module

public import SpectrumEndpointLaw

/-! The endpoint offsets cancel in the real width before any rounding. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Intervals
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {N M A B d e c b x y t a : ℝ} {i j n m : ℕ}

theorem leading (ha : a ∈ Icc 1 second.ell) :
    Tendsto (fun n : ℕ => endpoint n a/second.ell^n) atTop (𝓝 (8352*a*L₀)) := by
  have h := (tendsto_const_nhds (x:=(6:ℝ))).div_atTop (tendsto_pow_atTop_atTop_of_one_lt ell_gt)
  have ht := h.add ((normalized_rapid ha).tends.const_mul (8352*a))
  rw [zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [chosen ha] with n hn
  have hu := hn.2.2
  rw [qOf,div_eq_iff (by norm_num)] at hu
  change 6/second.ell^n+8352*a*(second.Q (dim (endpoint n a)) 1 n/second.ell^n) = _
  rw [← mul_div_assoc,← add_div]
  exact congrArg (fun x => x/second.ell^n) (by linarith only [hu])

theorem first_width :
    Tendsto (fun n : ℕ => (finish n-start n)/second.ell^n) atTop (𝓝 (8352*L₀*(second.ell-1))) := by
  have ht := (leading (a:=second.ell) ⟨ell_gt.le,le_rfl⟩).sub (leading (a:=1) ⟨le_rfl,ell_gt.le⟩)
  rw [show 8352*second.ell*L₀-8352*1*L₀=8352*L₀*(second.ell-1) by ring] at ht
  exact ht.congr' (Eventually.of_forall fun n => (sub_div _ _ _).symm)

theorem prediction_eq (n : ℕ) :
    8352*1*profile (n+1)-8352*second.ell*profile n=prediction n := by
  simp only [profile,prediction,slope,intercept,scale,Nat.cast_add,Nat.cast_one,pow_succ]
  ring

theorem second_width :
    Tendsto (fun n => width n-prediction n) atTop (𝓝 0) := by
  have ht := ((endpoint_limit (a:=1) ⟨le_rfl,ell_gt.le⟩).comp
    (tendsto_add_atTop_nat 1)).sub (endpoint_limit (a:=second.ell) ⟨ell_gt.le,le_rfl⟩)
  rw [sub_self] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply,width,start,finish,← prediction_eq]
  ring

theorem constants : 0 < slope ∧ intercept/slope = 23402282949/9391107671 := by
  norm_num [slope,intercept,correction,beta,z₀,L₀,eta,alpha,separation,peak,ell,len,rho,second]

theorem predict_grows : Tendsto prediction atTop atTop := by
  have hl := tendsto_natCast_atTop_atTop (R:=ℝ)
  have ht := (hl.const_mul_atTop constants.1).atTop_add (tendsto_const_nhds (x:=intercept))
  apply tendsto_atTop_mono' _ _ ht
  filter_upwards [ht.eventually (eventually_ge_atTop 0)] with n hn
  exact le_mul_of_one_le_left hn (one_le_pow₀ ell_rho.le)

theorem width_grows : Tendsto width atTop atTop := by
  have h := second_width.add_atTop predict_grows
  simpa using h

theorem width_law : WidthLaw :=
  ⟨constants.1,constants.2,first_width,second_width,width_grows⟩

end Sumsets.Spectra.IntegerFamily.Intervals
