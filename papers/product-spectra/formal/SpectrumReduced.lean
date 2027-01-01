module

public import SpectrumAllQuestion
public import SpectrumDense

/-! The possible cancellations in (18) are excluded by evaluations at zero and minus one. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.AllDegrees
open Polynomial Sumsets.Spectra.Three Sumsets.Spectra.Three.Family


theorem A_next (n : ℕ) : A (n+1) = Z n := by
  simp only [A,B,Z,AB]

theorem B_next (n : ℕ) : B (n+1) = C 2*Z n-C 2*X*A n := by
  simp only [A,B,Z,AB]

theorem Z_at_zero (n : ℕ) : (Z n).eval 0 = 3^n*67 := by
  induction n with
  | zero => norm_num [Z,A,B,AB]
  | succ n ih =>
    change (C 2*B (n+1)-A (n+1)).eval 0 = _
    rw [A_next, B_next]
    simp only [eval_sub,eval_mul,eval_C,eval_X,ih]
    ring

theorem B_at_neg (n : ℕ) : (B n).eval (-1) = 4^n*60 := by
  induction n with
  | zero => norm_num [B,AB]
  | succ n ih =>
    rw [B_next,Z]
    simp only [eval_sub,eval_mul,eval_C,eval_X,ih]
    ring

theorem good_X (n : ℕ) : IsCoprime X (Z n) := by
  have h : IsCoprime (X-C (0:ℚ)) (Z n) := by
    rw [(irreducible_X_sub_C _).coprime_iff_not_dvd,dvd_iff_isRoot,IsRoot.def,Z_at_zero]
    exact (show (0:ℚ) < 3^n*67 by positivity).ne'
  simpa using h

theorem good_B (n : ℕ) : IsCoprime (1+X) (B n) := by
  have h : IsCoprime (X-C (-1:ℚ)) (B n) := by
    rw [(irreducible_X_sub_C _).coprime_iff_not_dvd,dvd_iff_isRoot,IsRoot.def,B_at_neg]
    exact (show (0:ℚ) < 4^n*60 by positivity).ne'
  simpa [add_comm] using h

theorem Z_A {n : ℕ} (h : IsCoprime (A n) (B n)) : IsCoprime (Z n) (A n) := by
  have hc := (Pencil.constant (show (2:ℚ) ≠ 0 by norm_num) (A n)).mul_left h.symm
  simpa [sub_eq_add_neg,Z] using hc.add_mul_right_left (-1)

theorem A_B (n : ℕ) : IsCoprime (A n) (B n) := by
  induction n with
  | zero => exact Pencil.constant (by norm_num : (53:ℚ) ≠ 0) _
  | succ n ih =>
    rw [A_next,B_next]
    have hc := (Pencil.constant (show (2:ℚ) ≠ 0 by norm_num) (Z n)).mul_left (good_X n)
    have hh := ((hc.mul_left (Z_A ih).symm).neg_left.add_mul_right_left (C 2)).symm
    simpa only [Z,sub_eq_add_neg,add_comm] using hh

theorem reduced_pair (n : ℕ) : IsCoprime (U n) (V n) := by
  have h := A_B n
  have hz : IsCoprime (Z n) (B n) := by
    simpa only [sub_eq_add_neg,Z,add_comm] using h.neg_left.add_mul_right_left (C 2)
  apply (h.mul_right (Z_A h).symm).mul_left
  apply IsCoprime.mul_right
  · simpa only [neg_mul,sub_eq_add_neg] using
      ((good_B n).mul_left hz).add_mul_right_left (-(C (13/4)*X))
  have hh := Pencil.constant (by norm_num : (13/4:ℚ) ≠ 0) (Z n)
  simpa only [sub_eq_add_neg,add_comm] using
    (((hh.mul_left (good_X n)).mul_left hz.symm).neg_left.add_mul_right_left (1+X))

theorem V_ne (n : ℕ) : V n ≠ 0 := by
  apply mul_ne_zero
  · intro he
    have h := B_at_neg n
    rw [he,eval_zero] at h
    exact (show (0:ℚ) < 4^n*60 by positivity).ne h
  intro he
  have h := Z_at_zero n
  rw [he,eval_zero] at h
  exact (show (0:ℚ) < 3^n*67 by positivity).ne h

end Sumsets.Spectra.AllDegrees
