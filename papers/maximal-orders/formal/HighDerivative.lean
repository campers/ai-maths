module

public import IteratedBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section
namespace MaxOrder.Osc
open Finset Real

/-!
## A derivative estimate with variable order

Write d = k+1. The phase is in radians and derivatives have a prescribed
positive sign. The scale parameter is R = 8 d² t. No constants depend on d.
-/

theorem half_floor {x : ℝ} (hx : 2 ≤ x) : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
  linarith [Nat.lt_floor_add_one x]

theorem shifts {t d M : ℝ} (ht : 1 ≤ t) (hd : 1 ≤ d)
    (hM : exp (32*d*t) ≤ M) :
    ∃ Q r : ℕ, exp t / 2 ≤ (Q : ℝ) ∧
      M * exp (-((8*d+2)*t)) ≤ (r:ℝ) ∧
      (Q:ℝ) * r ≤ M * exp (-(8*d*t)) := by
  let x := M * exp (-((8*d+1)*t))
  have hpos : 0 < M := (exp_pos _).trans_le hM
  have h2 : 2 ≤ exp t := by linarith [add_one_le_exp t]
  have hx : 2 ≤ x := by
    refine h2.trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hM (exp_pos _).le)
    rw [← exp_add, exp_le_exp]
    nlinarith
  refine ⟨⌊exp t⌋₊, ⌊x⌋₊, half_floor h2, ?_, ?_⟩
  · refine le_trans ?_ (half_floor hx)
    have hh : exp (-t) ≤ 1/2 := by
      rw [exp_neg, inv_eq_one_div, div_le_div_iff₀ (exp_pos _) (by norm_num)]
      linarith
    rw [show -((8*d+2)*t) = -((8*d+1)*t) + -t by ring, exp_add, ← mul_assoc]
    change x * exp (-t) ≤ x / 2
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hh (by linarith)
  · calc
      _ ≤ exp t * x :=
        mul_le_mul (Nat.floor_le (exp_pos _).le) (Nat.floor_le (by linarith))
          (by positivity) (exp_pos _).le
      _ = _ := by
        dsimp [x]
        rw [mul_left_comm, ← exp_add, show t + -((8*d+1)*t) = -(8*d*t) by ring]

theorem lower_scale {t M l : ℝ} {k r : ℕ} (ht : 1 ≤ t) (hM : 0 < M) (hl : 0 < l)
    (hr : M * exp (-((8*((k:ℝ)+1)+2)*t)) ≤ (r:ℝ))
    (flo : exp (8*((k:ℝ)+1)^2*t-t) ≤ l * M^(k+1)) :
    exp t ≤ M * (l * (r:ℝ)^k) := by
  calc
    _ ≤ exp (8*((k:ℝ)+1)^2*t-t) * (exp (-((8*((k:ℝ)+1)+2)*t)))^k := by
      rw [← Real.exp_natCast_mul, ← exp_add, exp_le_exp]
      nlinarith [mul_nonneg (show (0:ℝ) ≤ k by positivity) (show 0 ≤ t by linarith)]
    _ ≤ l * M^(k+1) * (exp (-((8*((k:ℝ)+1)+2)*t)))^k :=
      mul_le_mul_of_nonneg_right flo (by positivity)
    _ = M * (l * (M * exp (-((8*((k:ℝ)+1)+2)*t)))^k) := by
      rw [pow_succ, mul_pow]
      ring
    _ ≤ _ := by gcongr

theorem upper_scale {t M u : ℝ} {k r Q : ℕ} (ht : 1 ≤ t)
    (hM : exp (32*((k:ℝ)+1)*t) ≤ M) (hu : 0 ≤ u)
    (hr : (Q:ℝ)*r ≤ M * exp (-(8*((k:ℝ)+1)*t)))
    (fup : u * M^(k+1) ≤ exp (8*((k:ℝ)+1)^2*t+t)) :
    u * ((Q:ℝ)*r)^k ≤ exp (-t) := by
  have hp := (exp_pos _).trans_le hM
  apply le_of_mul_le_mul_right _ hp
  calc
    _ ≤ u * (M * exp (-(8*((k:ℝ)+1)*t)))^k * M := by gcongr
    _ = u * M^(k+1) * exp (-(8*((k:ℝ)+1)*t))^k := by
      rw [pow_succ, mul_pow]
      ring
    _ ≤ exp (8*((k:ℝ)+1)^2*t+t) * exp (-(8*((k:ℝ)+1)*t))^k :=
      mul_le_mul_of_nonneg_right fup (by positivity)
    _ ≤ exp (-t) * exp (32*((k:ℝ)+1)*t) := by
      rw [← Real.exp_natCast_mul, ← exp_add, ← exp_add, exp_le_exp]
      nlinarith [mul_nonneg (show (0:ℝ) ≤ k by positivity) (show 0 ≤ t by linarith)]
    _ ≤ _ := mul_le_mul_of_nonneg_left hM (exp_pos _).le

theorem high_derivative {t M : ℝ} {k n : ℕ} {f : ℝ → ℝ} {a l u : ℝ}
    (ht : 1 ≤ t) (hM : exp (32*((k:ℝ)+1)*t) ≤ M) (hn : (n:ℝ) ≤ 2*M)
    (hl : 0 < l) (hu : 0 ≤ u) (hc : Control a (a+n) l u (k+1) f)
    (flo : exp (8*((k:ℝ)+1)^2*t-t) ≤ l * M^(k+1))
    (fup : u * M^(k+1) ≤ exp (8*((k:ℝ)+1)^2*t+t)) :
    ‖signal f a n‖ ≤ 8*M*loss t k := by
  obtain ⟨Q,r,hq,hr,hb⟩ := shifts ht (by linarith [Nat.cast_nonneg (α := ℝ) k]) hM
  have hp := (exp_pos _).trans_le hM
  have hr' : (0:ℝ) < r := lt_of_lt_of_le (by positivity) hr
  have hh : (Q:ℝ)*r ≤ M * exp (-t) := by
    refine hb.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hp.le)
    nlinarith [mul_nonneg (show (0:ℝ) ≤ k by positivity) (show 0 ≤ t by linarith)]
  exact iterated_bound (by linarith) hp (Nat.cast_pos.mp hr') hq hh hn hl hu hc
    (lower_scale ht hp hl hr flo) (upper_scale ht hM hu hb fup)

end MaxOrder.Osc
