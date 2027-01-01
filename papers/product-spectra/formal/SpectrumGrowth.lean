module

public import SpectrumGrowthQuestion
public import SpectrumBoundedGap

/-! Comparison of the real power law with separation at the real place. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {N m : ℕ} {a b r c : ℚ} {s x y z : ℝ}


theorem gamma_lt : gamma < 1 := by
  rw [gamma,div_lt_one (Real.log_pos (by norm_num : (1:ℝ) < 414/95))]
  exact Real.log_lt_log rho_pos (by norm_num [rho])

theorem small_gap_log {N : ℝ} (h : 66822 ≤ N) :
    gamma*Real.log N ≤ 20 - Real.log (65455/308473-dim N) := by
  have hn : 0 < N := by linarith only [h]
  have hg : 0 < gap (dim N) := sub_pos.mpr (all_real N h).2.1.2
  have ht := Real.log_le_log (mul_pos hg (Real.rpow_pos_of_pos hn gamma)) (estimate h).2
  rw [Real.log_mul hg.ne' (Real.rpow_pos_of_pos hn gamma).ne',Real.log_rpow hn,
    Real.log_mul (by norm_num : (8:ℝ) ≠ 0) (Real.rpow_pos_of_pos (by norm_num) gamma).ne',
    Real.log_rpow (by norm_num),gap,fixed_data.1] at ht
  have h₁ := log_base_two (m:=3) (by norm_num : (0:ℝ) < 8) (by norm_num)
  have h₂ := mul_le_mul_of_nonneg_left
    (log_base_two (m:=17) (by norm_num : (0:ℝ) < 100000) (by norm_num)) gamma_pos.le
  norm_num at h₁ h₂
  linarith only [ht,h₁,h₂,gamma_lt]

theorem Root.log_lower (H : Root N m a b r c s) :
    gamma/22020 * Real.log N ≤ exponent N := by
  have hn : (66822:ℝ) ≤ N := by exact_mod_cast H.large_N
  have he : (1:ℝ) ≤ exponent N := by exact_mod_cast H.cap_degree.1
  by_cases hm : 82 ≤ m
  · linarith only [small_gap_log hn,H.separation hm,he]
  have hm' : (m:ℝ) < 82 := by exact_mod_cast lt_of_not_ge hm
  have hg := mul_le_mul_of_nonneg_right gamma_lt.le
    (Real.log_nonneg (show (1:ℝ) ≤ N by linarith only [hn]))
  linarith only [hg,hm',H.log_range.2,he]

theorem Root.log_upper (H : Root N m a b r c s) :
    (exponent N : ℝ) ≤ 2/Real.log (414/95) * Real.log N := by
  have he : (exponent N:ℝ) ≤ 2*m := by exact_mod_cast H.cap_degree.2
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 414/95)
  rw [div_mul_eq_mul_div,le_div_iff₀ hl]
  linarith only [mul_le_mul_of_nonneg_right he hl.le,H.log_range.1]

theorem growth : Growth := by
  refine ⟨gamma_pos,fun N h => ?_⟩
  obtain ⟨m,a,b,r,c,s,H⟩ := build_root h
  exact ⟨H.log_lower,H.log_upper⟩

end Sumsets.Spectra.IntegerFamily
