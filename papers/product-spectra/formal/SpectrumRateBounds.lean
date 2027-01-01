module

public import SpectrumDefectBounds

/-! Exponential bounds at the selected length without moving either fixed point. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {d θ c : ℝ} {n k : ℕ}

variable (H : Drive second d c θ n)
include H


omit H in
theorem rho_gt : 3 < rho := by norm_num [rho]

omit H in
theorem rho_pos : 0 < rho := lt_trans (by norm_num) rho_gt

theorem excess (k : ℕ) : 0 < second.T d θ k-second.u := sub_pos.mpr (H.ts k)

theorem boost (h : k < n) :
    gap d*(second.ell*rho)^(k+1) ≤
      4*second.Q d θ (k+1)*(second.T d θ (k+1)-second.u) := by
  have hx (j : ℕ) (hj : j < n) :
      second.Q d θ j * gap d +
      second.ell*rho/4 * (second.Q d θ j*(second.T d θ j-second.u)) ≤
        second.Q d θ (j+1) * (second.T d θ (j+1)-second.u) / 4 := by
    have hh := mul_le_mul_of_nonneg_left (defect_bounds H hj).1 (H.pp j).le
    rw [defect] at hh
    rw [Q,len_eq,fixed_data.2.2.1]
    linarith only [hh]
  have hp := (parameters H).2.2
  induction k with
  | zero =>
    have h₀ := hx 0 h
    rw [Q] at h₀
    have he : second.ell*rho ≤ 16 := by rw [fixed_data.2.2.1]; norm_num [v]
    have hg := mul_pos ell_pos rho_pos
    rw [pow_one]
    linarith only [h₀,mul_pos hg (excess H 0),mul_le_mul_of_nonneg_left he hp.le]
  | succ j ih =>
    have h₁ := mul_le_mul_of_nonneg_right (ih (by omega)) (mul_pos ell_pos rho_pos).le
    rw [pow_succ _ (j+1)]
    linarith only [h₁,hx (j+1) h,mul_pos (H.pp (j+1)) hp]

theorem gap_upper : gap d * rho^n ≤ 8 := by
  have hn := H.index
  have hb : gap d*(second.ell*rho)^n ≤ 4*second.Q d θ n*(second.T d θ n-second.u) := by
    have he := boost H (show n-1 < n by omega)
    simpa only [Nat.sub_add_cancel hn] using he
  rw [mul_pow] at hb
  have ht : second.T d θ n-second.u ≤ 1 := by
    have hv := H.within
    change second.T d θ n ≤ 5+1/40 at hv
    change second.T d θ n-777/190 ≤ 1
    linarith only [hv]
  apply le_of_mul_le_mul_right _ (pow_pos ell_pos n)
  linarith only [hb,time_upper H,mul_le_mul_of_nonneg_left ht (H.pp n).le]

theorem first_gap : second.T d θ 0-second.u ≤ 36*gap d := by
  have hs := H.charge_le 0
  rw [S] at hs
  have h₀ : d*(second.T d θ 0-second.u) ≤ gap d*(1+second.u) := by
    unfold gap; linarith only [hs,fixed_data.2.2.2]
  linarith only [h₀,mul_le_mul_of_nonneg_right (parameters H).1.le (excess H 0).le,
    mul_le_mul_of_nonneg_left (by norm_num [second] : 1+second.u ≤ 6) (parameters H).2.2.le]

theorem one_step (hk : k < n) :
    second.T d θ (k+1)-second.u + 100*gap d ≤
    rho*(second.T d θ k-second.u + 100*gap d) := by
  have he := (defect_bounds H hk).2
  rw [defect] at he
  have ht : v-3 = (second.u-3)*rho := by
    linarith only [fixed_data.2.2.1,
      congrArg (fun z => z*rho) fixed_data.2.1]
  rw [ht] at he
  have hu : 1 < second.u-3 := by norm_num [second]
  have hi : second.u-3 < second.T d θ k-3 := sub_lt_sub_right (H.ts k) _
  have h' : second.T d θ (k+1)-second.u ≤
      rho*(second.T d θ k-second.u) + 144*gap d := by
    apply le_of_mul_le_mul_left _ (show 0 < second.u-3 from zero_lt_one.trans hu)
    linarith only [he,mul_le_mul_of_nonneg_right hi.le (excess H (k+1)).le,
      mul_le_mul_of_nonneg_right hu.le (parameters H).2.2.le]
  linarith only [h',mul_le_mul_of_nonneg_right rho_gt.le (parameters H).2.2.le,(parameters H).2.2]

theorem error_step (hk : k ≤ n) :
    second.T d θ k-second.u + 100*gap d ≤ 136*gap d*rho^k := by
  induction k with
  | zero => rw [pow_zero]; linarith only [first_gap H]
  | succ j ih =>
    rw [pow_succ]
    linarith only [one_step H hk,mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hk)) rho_pos.le]

theorem gap_lower : 1/200 ≤ gap d * rho^n := by
  have hb : 68/100 < second.T d θ n-second.u := by
    have hh : 5 < second.T d θ n := H.beyond
    change 68/100 < second.T d θ n-777/190
    linarith only [hh]
  linarith only [error_step H le_rfl,hb,(parameters H).2.2]

end Sumsets.Spectra.IntegerFamily
