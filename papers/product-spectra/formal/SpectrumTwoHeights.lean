module

public import SpectrumTupleHeight

/-! A lower bound for the projective height of the two eigenvalues and one. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {K : Type*} [Field K] [Height.AdmissibleAbsValues K]

open Height

/-- The ratio of two translated coordinates is a square divided by 18. -/
theorem double_height [CharZero K] {x y : K} (h : (x+2)*(y+2) = 18) :
    2*logHeight₁ y ≤ logHeight ![x,y,1] + 30*wt K := by
  have hx : x+2 ≠ 0 := left_ne_zero_of_mul (h ▸ (by norm_num : (18:K) ≠ 0))
  have he : (y+2)^2 = 18*((y+2)/(x+2)) := by
    rw [← h]
    field_simp
  have hf := logHeight₁_mul_le (18:K) ((y+2)/(x+2))
  rw [← he,logHeight₁_pow,logHeight₁_div_eq_logHeight] at hf
  push_cast at hf
  have ht := subH (y+2) 2
  rw [add_sub_cancel_right] at ht
  have h₂ := small_height K 2
  have h₁ := small_height K 18
  norm_num at h₁ h₂
  linarith only [h₁,h₂,ht,hf,translate_height x y]

theorem adjacent_height [CharZero K] {x y : K} (h : (x+2)*(y+2) = 18) :
    logHeight₁ x ≤ logHeight₁ y + 24*wt K := by
  have hy : y+2 ≠ 0 := right_ne_zero_of_mul (h ▸ (by norm_num : (18:K) ≠ 0))
  have he : x+2 = 18/(y+2) := (eq_div_iff hy).2 h
  have hf := divH (18:K) (y+2)
  rw [← he] at hf
  have ht := subH (x+2) 2
  rw [add_sub_cancel_right] at ht
  have h₂ := small_height K 2
  have h₁ := small_height K 18
  norm_num at h₁ h₂
  linarith only [h₁,h₂,ht,hf,addH y 2]

end Sumsets.Spectra.IntegerFamily
