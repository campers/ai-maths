module

public import SpectrumBinaryTrace

/-! A strict inequality one doubling before the prescribed radius. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Binary
open Polynomial

variable {x y z t u v : A} {r s : ℝ} {k n m : ℕ}


/-- At index 2m the test radius satisfies r^(2m-1)=2^(-m). -/
structure Radius (z : A) (m : ℕ) : Prop where
  size : 0 < m
  eq : ‖z‖^(2*m-1) = (1/2:ℝ)^m

theorem Radius.lower (h : Radius z m) : 1/2 ≤ ‖z‖ := by
  have hm := h.size
  rw [← pow_le_pow_iff_left₀ (n:=2*m-1) (by norm_num) (norm_nonneg z) (by omega),h.eq]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

theorem Radius.lt (h : Radius z m) : ‖z‖ < 1 := by
  refine lt_of_pow_lt_pow_left₀ (2*m-1) (by norm_num) ?_
  rw [h.eq,one_pow]
  exact pow_lt_one₀ (by norm_num) (by norm_num) h.size.ne'

theorem Radius.square (h : Radius z m) : ‖z‖^2 < 1/2 := by
  have hm := h.size
  refine lt_of_pow_lt_pow_left₀ m (by norm_num) ?_
  rw [← pow_mul,← h.eq]
  conv_lhs => rw [show 2*m = 2*m-1+1 by omega,pow_succ]
  exact mul_lt_of_lt_one_right (by rw [h.eq]; positivity) h.lt

theorem Radius.slack (h : Radius z m) : (1/2:ℝ)^m < ‖z‖^(2*(m-1)) := by
  have hm := h.size
  rw [← h.eq,show 2*m-1 = 2*(m-1)+1 by omega,pow_succ]
  exact mul_lt_of_lt_one_right (pow_pos (by linarith only [h.lower]) _) h.lt

theorem descend {m : ℕ} (hm : 0 < m) (h : (1/2:ℝ)^(2*m) < r^(2*(2*m-1)))
    (hr : 0 ≤ r) (hr' : r ≤ 1) :
    (1/2:ℝ)^m < r^(2*(m-1)) ∧ (1/2:ℝ)^m < r^(2*m-1) := by
  rw [pow_mul',pow_mul'] at h
  have ht := lt_of_pow_lt_pow_left₀ 2 (pow_nonneg hr _) h
  exact ⟨ht.trans_le (pow_le_pow_of_le_one hr hr' (by omega)),ht⟩

theorem mul_radius (hr : 0 < r) (hl : 1/2 ≤ r) (hm : 0 < m)
    (ht : (1/2:ℝ)^m < r^(2*m-1)) : 1/2*(1/2:ℝ)^m < (r^m)^2 := by
  rw [← pow_mul,mul_comm m,show 2*m = 2*m-1+1 by omega,pow_succ,mul_comm _ r]
  exact (mul_le_mul_of_nonneg_right hl (by positivity)).trans_lt (mul_lt_mul_of_pos_left ht hr)

end Sumsets.Spectra.IntegerFamily.Binary
