module

public import SpectrumRateBounds
public import SpectrumTailContinuous

/-! Explicit two-sided bounds with the logarithmic exponent from Theorem 2, for every real partner in the stated range. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {d e θ φ c b N : ℝ} {n j : ℕ}


theorem ell_gt : 1 < second.ell := by rw [ell_value]; norm_num

theorem gamma_pos : 0 < gamma := by
  rw [gamma,← ell_value]
  exact div_pos (Real.log_pos (lt_trans (by norm_num) rho_gt)) (Real.log_pos ell_gt)

theorem ell_pow (n : ℕ) : (second.ell^n)^gamma = rho^n := by
  have hl : second.ell^gamma = rho := by
    rw [gamma,← ell_value,Real.rpow_def_of_pos ell_pos,mul_div_cancel₀ _
      (Real.log_pos ell_gt).ne',Real.exp_log rho_pos]
  rw [← Real.rpow_natCast_mul ell_pos.le,mul_comm,Real.rpow_mul_natCast ell_pos.le,hl]

theorem partner_bounds (h : 66822 ≤ N) (H : Drive second d (cOf N) θ n) :
    second.ell^n ≤ N ∧ N ≤ 100000*second.ell^n := by
  have hq := (large h).2.2
  have h₁ := (time_lower (θ:=θ) (d:=d) ⟨H.lo.le,H.hi.le⟩
    (Ioc_subset_Icc_self H.fraction) n).trans (H.start.trans_eq hq)
  have h₂ := H.stop
  rw [hq] at h₂
  have h₃ := mul_le_mul_of_nonneg_right ((factor_upper θ).trans (show second.ell ≤ 5 by
    rw [ell_value];norm_num)) (H.pp n).le
  have h₄ := one_le_pow₀ ell_gt.le (n:=n)
  unfold qOf at h₁ h₂
  exact ⟨by linarith only [h₁,h],by linarith only [h₂,h₃,h₄,time_upper H]⟩

theorem estimate (h : 66822 ≤ N) :
    1/200 ≤ gap (dim N)*N^gamma ∧ gap (dim N)*N^gamma ≤ 8*(100000:ℝ)^gamma := by
  obtain ⟨n,θ,H⟩ := selected h
  obtain ⟨hl,hu⟩ := partner_bounds h H
  have hp := (parameters H).2.2
  have hl' := Real.rpow_le_rpow (pow_pos ell_pos n).le hl gamma_pos.le
  have hu' := Real.rpow_le_rpow (by linarith only [h] : 0 ≤ N) hu gamma_pos.le
  rw [ell_pow] at hl'
  rw [Real.mul_rpow (by norm_num) (pow_pos ell_pos n).le,ell_pow] at hu'
  exact ⟨(gap_lower H).trans (mul_le_mul_of_nonneg_left hl' hp.le),
    (mul_le_mul_of_nonneg_left hu' hp.le).trans (by
      rw [mul_left_comm]
      exact (mul_le_mul_of_nonneg_left (gap_upper H)
        (Real.rpow_pos_of_pos (by norm_num) gamma).le).trans_eq (mul_comm _ _))⟩

theorem power_law : PowerLaw := by
  refine ⟨gamma_pos,1/200,8*(100000:ℝ)^gamma,by norm_num,by positivity,fun N h => ?_⟩
  simpa only [gap,fixed_data.1] using estimate h

end Sumsets.Spectra.IntegerFamily
