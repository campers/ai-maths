module

public import SparseShift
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
## Iteration with constants independent of the order

A single separation r works at all depths. The total available length is fixed,
and all the phases on shorter intervals are estimated relative to the initial M.
-/

def loss (t : ℝ) (k : ℕ) := exp (-t / (2 : ℝ)^k)

theorem loss_pos (t : ℝ) (k : ℕ) : 0 < loss t k := exp_pos _

theorem loss_min {t : ℝ} (ht : 0 ≤ t) (k : ℕ) : exp (-t) ≤ loss t k := by
  apply exp_le_exp.mpr
  have h : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
  rw [le_div_iff₀ (by positivity)]
  nlinarith

theorem loss_square (t : ℝ) (k : ℕ) : loss t (k+1)^2 = loss t k := by
  unfold loss
  rw [sq, ← exp_add, pow_succ]
  congr 1
  field_simp
  ring

theorem step_scale {Q : ℕ} {t M : ℝ} (ht : 0 ≤ t)
    (hQ : exp t / 2 ≤ (Q:ℝ)) (k : ℕ) :
    4*M^2 + 2*M*Q*(8*M*loss t k) ≤ Q*(7*M*loss t (k+1))^2 := by
  have ha : 1/2 ≤ (Q:ℝ) * loss t k := by
    calc
      _ = exp t / 2 * exp (-t) := by rw [exp_neg]; field_simp
      _ ≤ _ := mul_le_mul hQ (loss_min ht _) (exp_pos _).le (by positivity)
  have hb := mul_le_mul_of_nonneg_left ha (sq_nonneg M)
  rw [mul_pow, loss_square]
  nlinarith [sq_nonneg M]

theorem iterated_bound {t M : ℝ} {Q r : ℕ} (ht : 0 ≤ t) (hM : 0 < M)
    (hr : 0 < r) (hQ : exp t / 2 ≤ (Q:ℝ))
    (hH : (Q:ℝ) * r ≤ M * exp (-t))
    {k n : ℕ} {f : ℝ → ℝ} {a l u : ℝ} (hn : (n:ℝ) ≤ 2*M)
    (hl : 0 < l) (hu : 0 ≤ u)
    (hc : Control a (a+n) l u (k+1) f)
    (hlo : exp t ≤ M * (l * (r:ℝ)^k))
    (hup : u * ((Q:ℝ)*r)^k ≤ exp (-t)) :
    ‖signal f a n‖ ≤ 8*M*loss t k := by
  have hq : 0 < Q := Nat.cast_pos.mp ((show 0 < exp t / 2 by positivity).trans_le hQ)
  induction k generalizing n f a l u with
  | zero =>
    simp only [pow_zero, mul_one] at hlo hup
    have hu' := hup.trans (exp_le_one_iff.mpr (neg_nonpos.mpr ht))
    have h' : l⁻¹ ≤ M * exp (-t) := by
      rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _), inv_mul_le_iff₀ hl, mul_comm l]
      exact hlo
    have he := mul_le_mul hn hup hu (by positivity : 0 ≤ 2*M)
    refine (first_test hc hl hu').trans ?_
    simp only [loss, pow_zero, div_one]
    nlinarith [mul_pos hM (exp_pos (-t))]
  | succ k ih =>
    have hs : (↑(Q*r:ℕ):ℝ) ≤ M * loss t (k+1) := by
      rw [Nat.cast_mul]
      exact hH.trans (mul_le_mul_of_nonneg_left (loss_min ht _) hM.le)
    have hp := loss_pos t (k+1)
    by_cases hN : Q*r ≤ n
    · have hstep := step_scale (M := M) ht hQ k
      have hk := loss_pos t k
      refine (sparse_step (r := r) hq hn (by positivity) (by positivity) hstep ?_).trans ?_
      · intro i hi j hj
        let b : ℝ := (i:ℝ)*r - j*r
        have ha : (j:ℝ) + 1 ≤ i := by exact_mod_cast Nat.succ_le_iff.mpr hj
        have hb : (i:ℝ) ≤ Q := by exact_mod_cast (mem_range.mp hi).le
        have hr' : (r:ℝ) ≤ b := by
          dsimp [b]
          linarith [mul_le_mul_of_nonneg_right ha (show 0 ≤ (r:ℝ) by positivity)]
        have hb' : b ≤ (Q:ℝ)*r := by
          dsimp [b]
          linarith [mul_le_mul_of_nonneg_right hb (show 0 ≤ (r:ℝ) by positivity),
            show 0 ≤ (j:ℝ)*r by positivity]
        have hpos : 0 < b := (Nat.cast_pos.mpr hr).trans_le hr'
        have hsub : a + ↑(j*r:ℕ) + ↑(n-Q*r:ℕ) + b ≤ a + n := by
          rw [Nat.cast_sub hN, Nat.cast_mul, Nat.cast_mul]
          dsimp [b]
          linarith [mul_le_mul_of_nonneg_right hb (show 0 ≤ (r:ℝ) by positivity)]
        have hc' := control_delta hc hpos
          (show a ≤ a + ↑(j*r:ℕ) by exact le_add_of_nonneg_right (by positivity)) hsub
        apply ih ((Nat.cast_le.mpr (Nat.sub_le _ _)).trans hn) (by positivity) (by positivity) hc'
        · refine hlo.trans ?_
          rw [pow_succ']
          rw [← mul_assoc l]
          gcongr
        · refine le_trans ?_ hup
          rw [pow_succ', ← mul_assoc u]
          gcongr
      · linarith
    · have hsmall := (norm_signal f a n).trans
        ((Nat.cast_le.mpr (le_of_not_ge hN)).trans hs)
      nlinarith [mul_pos hM hp]

end MaxOrder.Osc
