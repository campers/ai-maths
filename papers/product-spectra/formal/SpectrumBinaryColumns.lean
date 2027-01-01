module

public import SpectrumBinaryInduction

/-! At the test point only the left coordinate cancels. The right stays nonzero on the entire circle. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Binary
open Polynomial

variable {x y z t u v : A} {r s : ℝ} {k n m : ℕ}


theorem col_zero :
    Close (left 0 0) 1 ∧ ‖right 0 0‖ ≤ 1/2 := by
  obtain ⟨hl,hr⟩ := first 0
  rw [hl,hr]
  constructor
  · have h := odd_close 293
    norm_num at h
    exact h
  have h := half 638
  norm_num at h
  exact h

theorem origin (m : ℕ) :
    ‖left 0 (2*m)‖ = (1/2:ℝ)^m ∧ ‖right 0 (2*m)‖ ≤ (1/2:ℝ)^m := by
  rw [(columns 0).1.at_zero,(columns 0).2.at_zero,norm_mul,norm_mul,norm_pow,norm_neg,
    fourteen,col_zero.1.eq,norm_one,mul_one]
  exact ⟨rfl,mul_le_of_le_one_right (by positivity) (col_zero.2.trans (by norm_num))⟩

theorem Radius.right_eq (h : Radius z (2^k)) :
    ‖right z (2*2^k)‖ = (1/2:ℝ)^(2^k) := by
  have hb : ‖right z 0‖ ≤ 1/2 := by rw [(first z).2,← (first 0).2]; exact col_zero.2
  have hg := h.product (columns z).2 (hb.trans (by norm_num)) (start h.lt).2
  have hv := (columns z).2.step k
  rw [pow_succ'] at hv
  rw [hv,skip,hg.eq,norm_pow,h.eq]
  rw [hg.eq,norm_mul,norm_pow,norm_pow,h.eq,(det_close h.lt).eq,fourteen]
  exact mul_lt_of_lt_one_right (by positivity) (hb.trans_lt (by norm_num))

theorem Radius.left_lt (h : Radius z (2^k)) (he : z^(2*2^k-1) = 14^(2^k)) :
    ‖left z (2*2^k)‖ < (1/2:ℝ)^(2^k) := by
  have ha : Close (left z 0) 1 := by rw [(first z).1,← (first 0).1]; exact col_zero.1
  have hg := h.product (columns z).1 (by rw [ha.eq,norm_one]) (start h.lt).1
  have hv := (columns z).1.step k
  rw [pow_succ'] at hv
  rw [he] at hg
  have ht := hg.cancel (((det_close h.lt).pow (2^k)).one ha)
  rwa [hv,← fourteen,← norm_pow]

end Sumsets.Spectra.IntegerFamily.Binary
