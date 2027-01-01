module

public import SpectrumMovingRates

/-! The precise limit of the dimension gap and the two terms needed one order further. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Intervals
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {a : ℝ}

variable (ha : a ∈ Icc 1 second.ell)
include ha

theorem normalized_rapid : Rapid (fun n => normalized (rate a n) n) L₀ := by
  have h := (left_power ha).mul ((big_rapid ha).sub (head_rapid ha))
  rw [one_mul] at h
  refine rapid_solve (g:=fun n => big (rate a n)-finalRatio a n) (h.congr ?_)
    ((big_rapid ha).sub (last_rapid ha)) (by norm_num [peak])
  filter_upwards [chosen ha] with n hn
  exact (times hn.2.1).1.symm

theorem scaled_rapid : Rapid (fun n => scaled (rate a n) n) z₀ := by
  have h := (normalized_rapid ha).mul ((last_rapid ha).sub (small_rapid ha))
  have k := (right_power ha).mul ((rapid_const (2-second.σ)).add (H_rapid ha))
  rw [one_mul] at k
  refine rapid_solve (h.congr ?_) k (by have := eta_pos;norm_num [second]; linarith)
  filter_upwards [chosen ha] with n hn
  exact (times hn.2.1).2.trans (mul_comm _ _)

theorem gap_limit : Tendsto (fun n : ℕ => rho^n*(second.D-dim (endpoint n a))) atTop (𝓝 kappa) := by
  have h := ((rate_rapid ha).tends.mul_const second.D).mul (scaled_rapid ha).tends
  rw [← pow_two] at h
  refine h.congr' ?_
  filter_upwards [chosen ha] with n hn
  have hd : 0 < rate a n := hn.2.1.dp
  have he : 0 < second.D := by rw [fixed_data.1];norm_num
  change rate a n*second.D*(rho^n*invDiff (rate a n)) = rho^n*(second.D-rate a n)
  unfold invDiff gap
  field_simp

theorem beta_rapid : Rapid (fun n => scaled (rate a n) n * H (rate a n)/(second.u-3)) beta :=
  ((scaled_rapid ha).mul (H_rapid ha)).div (rapid_const _) (by norm_num [second])

theorem correction_rapid : Rapid (fun n => leftBase (rate a n)^n*scaled (rate a n) n*
    adjust (rate a n)) correction := by
  simpa only [one_mul,correction] using
    ((left_power ha).mul (scaled_rapid ha)).mul (adjust_rapid ha)

theorem end_ratio_limit :
    Tendsto (fun n => second.endRatio (rate a n) 1 n)
      atTop (𝓝 (1+4/(2-6*second.D))) := by
  have ht := (rate_rapid ha).tends.mul ((last_rapid ha).tends.const_add 1)
  have h₁ := (((last_rapid ha).tends.sub_const 1).div (ht.const_sub 2)
    (by norm_num [fixed_data.1])).const_add 1
  rw [show (5:ℝ)-1=4 by norm_num,show (1:ℝ)+5=6 by norm_num,mul_comm second.D] at h₁
  refine h₁.congr' ?_
  filter_upwards [chosen ha] with n hn
  have hh := hn.2.1.charge hn.2.1.index
  change 1+(finalRatio a n-1)/(2-rate a n*(1+finalRatio a n))=_
  rw [endRatio,show 2-rate a n*(1+finalRatio a n)=second.S (rate a n) 1 n by
    unfold finalRatio rate;linarith only [hh]]
  rfl

end Sumsets.Spectra.IntegerFamily.Intervals
