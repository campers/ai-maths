module

public import SpectrumInputSize
public import SpectrumHeightInputs

/-! Elementary square root and logarithm bounds for the successive parameter ranges. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Distribution

/-- Last parameter in the m-th range, allowing the factor 500000 in C1321. -/
@[expose] def cutoff (m : ℕ) := ⌊500000*(414/95:ℝ)^m⌋₊
@[expose] def ratio := Real.sqrt (414/95)

theorem ratio_ge : 2 ≤ ratio := by
  rw [ratio,Real.le_sqrt (by norm_num) (by norm_num)]
  norm_num

theorem ratio_pos : 0 < ratio := lt_of_lt_of_le (by norm_num) ratio_ge

theorem ratio_square (m : ℕ) : (ratio^m)^2 = (414/95:ℝ)^m := by
  rw [← pow_mul,mul_comm m, pow_mul,ratio,Real.sq_sqrt (by norm_num)]

theorem cutoff_pos (m : ℕ) : 1 ≤ cutoff m := by
  apply Nat.le_floor
  have he := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 414/95) (n:=m)
  norm_num
  linarith only [he]

theorem cutoff_le (m : ℕ) : (cutoff m : ℝ) ≤ 500000*(414/95:ℝ)^m :=
  Nat.floor_le (by positivity)

theorem sqrt_cutoff (m : ℕ) : Real.sqrt (cutoff m) ≤ 1000*ratio^m := by
  have hr := pow_pos ratio_pos m
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [mul_pow,ratio_square]
  exact (cutoff_le m).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

theorem log_cutoff (m : ℕ) : Real.log (2*(cutoff m:ℝ)) ≤ 20*(m+1:ℝ) := by
  have hc : (0:ℝ) < cutoff m := by exact_mod_cast cutoff_pos m
  have h := Real.log_le_log (by positivity : 0 < 2*(cutoff m:ℝ))
    (mul_le_mul_of_nonneg_left (cutoff_le m) (by norm_num))
  rw [← mul_assoc,Real.log_mul (by norm_num : (2*500000:ℝ) ≠ 0) (by positivity),Real.log_pow] at h
  have h₁ := log_base_two (m:=20) (by norm_num : (0:ℝ)<2*500000) (by norm_num)
  have h₂ := mul_le_mul_of_nonneg_left
    (log_base_two (m:=3) (by norm_num : (0:ℝ)<414/95) (by norm_num)) (Nat.cast_nonneg m)
  norm_num only [Nat.cast_ofNat] at h₁ h₂
  linarith only [h,h₁,h₂,Nat.cast_nonneg (α:=ℝ) m]

theorem log_coeff {i : Bool} {m : ℕ} (hm : 1 ≤ m) :
    Real.log (2*(maxCoeff (family i m):ℝ)) ≤ 65*(m+1:ℝ) := by
  obtain ⟨_,hl,hu⟩ := input_size i m hm
  have hs : (0:ℝ) < maxCoeff (family i m) := by exact_mod_cast hl
  have ha : 2*(maxCoeff (family i m):ℝ) ≤ 2^(64*(m+1)+1) := by
    rw [pow_succ,mul_comm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hu) (by norm_num)
  have hx := log_base_two (by positivity) ha
  push_cast at hx
  linarith only [hx,Nat.cast_nonneg (α:=ℝ) m]

end Sumsets.Spectra.IntegerFamily.Distribution
