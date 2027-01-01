module

public import SpectrumExponential

/-! An elementary second-order bound for an nth power with a moving base. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Intervals
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {N M A B d e c b x y t a : ℝ} {i j n m : ℕ} {f g : ℕ → ℝ}

theorem power_error (n : ℕ) (x : ℝ) (h : n*|x| ≤ 1/2) :
    |(1+x)^n-1| ≤ 2*n*|x| ∧ |(1+x)^n-1-n*x| ≤ (n*|x|)^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ] at h ⊢
    have hn : n*|x| ≤ 1/2 := by linarith only [h,abs_nonneg x]
    obtain ⟨ha,hb⟩ := ih hn
    have hg : |((1+x)^n-1)*x| ≤ 2*n*|x| * |x| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right ha (abs_nonneg _)
    rw [pow_succ]
    constructor
    · rw [show (1+x)^n*(1+x)-1=((1+x)^n-1)+x+((1+x)^n-1)*x by ring]
      refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
        (add_le_add_left ha _)) hg).trans ?_)
      linarith only [mul_le_mul_of_nonneg_right hn (abs_nonneg x)]
    rw [show (1+x)^n*(1+x)-1-(n+1)*x=((1+x)^n-1-n*x)+((1+x)^n-1)*x by ring]
    exact (abs_add_le _ _).trans ((add_le_add hb hg).trans
      (by linarith only [sq_nonneg |x|]))

theorem Decays.power (h : Decays f) : Rapid (fun n : ℕ => (1+f n)^n) 1 := by
  apply rapid_of
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have ht := (h.weight 2).const_mul 2
  rw [mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ ht
  filter_upwards [eventually_ge_atTop 1,h.slow.eventually (gt_mem_nhds
    (by norm_num : (0:ℝ) < 1/2))] with n hn hl
  have hs := (zero_le_one.trans (speed_pos hn))
  rw [norm_mul,Real.norm_of_nonneg hs,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (power_error n (f n) hl.le).1 hs).trans_eq ?_
  rw [speed];ring

theorem Decays.remainder (h : Decays f) :
    Tendsto (fun n : ℕ => second.ell^n*((1+f n)^n-1-n*f n)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ h.squared
  filter_upwards [h.slow.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with n hl
  rw [norm_mul,Real.norm_of_nonneg (pow_pos ell_pos n).le,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (power_error n (f n) hl.le).2 (pow_pos ell_pos n).le

end Sumsets.Spectra.IntegerFamily.Intervals
