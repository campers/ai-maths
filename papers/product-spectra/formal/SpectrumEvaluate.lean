module

public import SpectrumCoordinate
public import SpectrumFullDegree

/-! Formula (18) on the whole closed parameter interval. Its denominator is positive. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.AllDegrees
open Polynomial Sumsets.Spectra.Three Sumsets.Spectra.Three.Family

variable {d : ℝ} {n : ℕ}


theorem eval_Z (eq : aeval (coord d) (A n) = first.s d n*aeval (coord d) (B n)) :
    aeval (coord d) (Z n) = (2-first.s d n)*aeval (coord d) (B n) := by
  simp [Z,eq,sub_mul]

theorem eval_vector (h : d ∈ domain) (n : ℕ) :
    aeval (coord d) (A n) = first.s d n*aeval (coord d) (B n) ∧
      0 < aeval (coord d) (B n) := by
  induction n with
  | zero => norm_num [A,B,AB,s,first]
  | succ k ih =>
    have he : aeval (coord d) (B (k+1)) = 2*gap d k*aeval (coord d) (B k) := by
      rw [B_next,map_sub,map_mul,map_mul,map_mul,eval_Z ih.1,ih.1]
      norm_num [gap]
      ring
    rw [he,A_next,eval_Z ih.1,← mul_assoc,recursion h k]
    exact ⟨rfl,mul_pos (mul_pos (by norm_num) (gap_pos h k)) ih.2⟩

theorem eval_V (h : d ∈ domain) (n : ℕ) :
    0 < aeval (coord d) (V n) := by
  obtain ⟨he,hp⟩ := eval_vector h n
  rw [V,map_mul,eval_Z he]
  exact mul_pos hp (mul_pos (by linarith only [(strip_s h n).2]) hp)

theorem eval_U (h : d ∈ domain) (n : ℕ) :
    aeval (coord d) (U n) = height n d * aeval (coord d) (V n) := by
  have he := (eval_vector h n).1
  rw [U,V,map_mul,map_mul,map_sub,map_mul,map_mul,map_mul,eval_Z he,he]
  norm_num
  linarith only [congrArg (fun x => x*aeval (coord d) (B n)^2) (target h n)]

theorem eval_root (h : d ∈ domain) {c : ℚ} (hc : height n d = c) :
    aeval (coord d) (U n-C c*V n) = 0 := by
  simp [eval_U h,hc]

end Sumsets.Spectra.AllDegrees
