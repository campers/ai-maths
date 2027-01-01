module

public import SpectrumBinaryNorm

/-! Leading terms under products, powers and differences. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Binary
open Polynomial

variable {x y z t u v : A} {r s : ℝ} {k n m : ℕ}


/-- Equality to leading order in the 2-adic norm. -/
@[expose] def Close (x y : A) : Prop := ‖x-y‖ < ‖y‖

theorem Close.eq (h : Close x y) : ‖x‖ = ‖y‖ := by
  rw [← sub_add_cancel x y]
  exact ultra.add_eq_right_of_lt norm_neg h

theorem Close.pos (h : Close x y) : 0 < ‖y‖ := lt_of_le_of_lt (norm_nonneg _) h

theorem Close.mul (h : Close x y) (g : Close z t) : Close (x*z) (y*t) := by
  unfold Close
  rw [show x*z-y*t = (x-y)*z+y*(z-t) by ring,norm_mul]
  apply add_lt
  · rw [norm_mul,g.eq]; exact mul_lt_mul_of_pos_right h g.pos
  rw [norm_mul]; exact mul_lt_mul_of_pos_left g h.pos

theorem Close.pow (h : Close x y) (n : ℕ) : Close (x^n) (y^n) := by
  induction n with
  | zero => simp [Close]
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

theorem Close.remove (h : Close x y) (g : ‖z‖ < ‖y‖) : Close (x-z) y := by
  unfold Close
  rw [show x-z-y = (x-y)-z by ring]
  exact sub_lt h g

theorem Close.cancel (h : Close x y) (g : Close z y) : ‖x-z‖ < ‖y‖ := by
  rw [show x-z = (x-y)-(z-y) by ring]
  exact sub_lt h g

theorem Close.one (h : Close x y) (g : Close z 1) : Close (x*z) y := by
  simpa using h.mul g

theorem odd_close (n : ℕ) : Close (2*(n:A)+1) 1 := by
  rw [Close,add_sub_cancel_right,norm_one]
  exact lt_of_le_of_lt (half n) (by norm_num)

theorem det_close (h : ‖z‖ < 1) : Close (14-2*z) 14 := by
  rw [Close,sub_right_comm,sub_self,zero_sub,norm_neg,norm_mul,two,fourteen]
  exact mul_lt_of_lt_one_right (by norm_num) h

end Sumsets.Spectra.IntegerFamily.Binary
