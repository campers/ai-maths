module

public import SpectrumTransitionSum

/-! Changing from the interval index to the actual integer cutoff. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Intervals
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {N M A B d e c b x y t a : ℝ} {i j n m : ℕ}

theorem gamma_lt : gamma < 1 := by
  rw [gamma,← ell_value,div_lt_one (Real.log_pos ell_gt)]
  exact Real.log_lt_log rho_pos (by norm_num [rho,ell_value])

theorem at_base (n : ℕ) : (second.ell^n)^(1-gamma) = scale n := by
  rw [Real.rpow_sub (pow_pos ell_pos _),Real.rpow_one,ell_pow,scale,div_pow]

theorem order_bounds (hn : 2 ≤ n) (h : x ∈ Ico (start n) (start (n+1))) :
    Real.log second.ell*speed n ≤ order x ∧
      order x ≤ (500000^(1-gamma)*(Real.log 500000+Real.log second.ell))*speed n := by
  obtain ⟨hl,hu⟩ := timespan hn h.1 h.2
  have hp := pow_pos ell_pos n
  have hx := hp.trans_le hl
  have hv : 0 ≤ 1-gamma := sub_nonneg.mpr gamma_lt.le
  have hg : 0 ≤ Real.log x := Real.log_nonneg ((one_le_pow₀ ell_gt.le).trans hl)
  have hl' := Real.log_le_log hp hl
  have hu' := Real.log_le_log hx hu
  rw [Real.log_mul (by norm_num) hp.ne',Real.log_pow] at hu'
  rw [Real.log_pow] at hl'
  have ha := Real.rpow_le_rpow hp.le hl hv
  have hb := Real.rpow_le_rpow hx.le hu hv
  rw [at_base] at ha
  rw [Real.mul_rpow (by norm_num) hp.le,at_base] at hb
  unfold order speed
  constructor
  · refine le_trans (le_of_eq ?_) (mul_le_mul ha hl'
      (mul_nonneg (Nat.cast_nonneg n) (Real.log_pos ell_gt).le) (by positivity))
    ring
  have he : Real.log x ≤ n*(Real.log 500000+Real.log second.ell) := by
    have hh : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    linarith only [hu',le_mul_of_one_le_left (Real.log_nonneg
      (by norm_num : (1:ℝ) ≤ 500000)) hh]
  have hs := scale_pos n
  exact (mul_le_mul hb he hg (by positivity)).trans_eq (by ring)

theorem through_order : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ Y : ℕ in atTop,
    c*order Y ≤ (transitions Y).card ∧ ((transitions Y).card:ℝ) ≤ C*order Y := by
  let L := Real.log second.ell
  let U := (500000:ℝ)^(1-gamma)*(Real.log 500000+Real.log second.ell)
  have hl : 0 < L := Real.log_pos ell_gt
  have hu : 0 < U := mul_pos (by positivity) (add_pos (Real.log_pos (by norm_num)) hl)
  obtain ⟨c,C,hc,hC,h⟩ := through
  refine ⟨c/U,C/L,div_pos hc hu,div_pos hC hl,?_⟩
  obtain ⟨m,hm⟩ := eventually_atTop.1 h
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (start (max m 2)))] with Y hy
  obtain ⟨n,hn,hl',hu'⟩ := place (le_max_right _ _) hy
  obtain ⟨hx,he⟩ := hm n ((le_max_left _ _).trans hn) Y ⟨hl',hu'⟩
  obtain ⟨hp,hq⟩ := order_bounds ((le_max_right _ _).trans hn) ⟨hl',hu'⟩
  constructor
  · apply (mul_le_mul_of_nonneg_left hq (div_pos hc hu).le).trans
    rw [← mul_assoc,show c/U*U=c from div_mul_cancel₀ _ hu.ne']
    exact hx
  apply he.trans
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hp (div_pos hC hl).le)
  rw [← mul_assoc,show C/L*L=C from div_mul_cancel₀ _ hl.ne']

end Sumsets.Spectra.IntegerFamily.Intervals
