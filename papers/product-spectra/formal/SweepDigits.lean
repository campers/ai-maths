module

public import SweepTest
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.Inductions
public import Mathlib.Data.ZMod.Basic

/-! Recovering small coefficients from evaluation at a power of two. -/

public section
namespace Sumsets.Spectra.IntegerFamily.Certificates
open Polynomial

noncomputable section

variable {d p : ℕ}

theorem eval_split (P : ℕ[X]) (x : ℕ) :
    P.eval x = P.coeff 0 + x*P.divX.eval x := by
  have h := congrArg (eval x) (X_mul_divX_add P)
  rw [eval_add,eval_mul,eval_C,eval_X,add_comm] at h
  exact h.symm

theorem digit_p (P : ℕ[X]) (hp : P.eval 1 < radix)
    (h : multiples p (P.eval radix) d) : ∀ i < d, p ∣ P.coeff i := by
  induction d generalizing P with
  | zero => simp
  | succ d ih =>
    rw [eval_split P 1,one_mul] at hp
    have h₁ := Nat.mod_eq_of_lt (show P.coeff 0 < radix by omega)
    have h₂ := Nat.div_eq_of_lt (show P.coeff 0 < radix by omega)
    rw [multiples,Bool.and_eq_true,beq_iff_eq,eval_split P radix,
      Nat.add_mul_mod_self_left,h₁,Nat.add_mul_div_left _ _ (by decide : 0 < radix),
      h₂,zero_add] at h
    intro i hi
    cases i with
    | zero => exact Nat.dvd_of_mod_eq_zero h.1
    | succ i =>
      rw [← coeff_divX]
      exact ih _ (by omega) h.2 _ (by omega)

theorem zero_of_digits {K : Type*} [Field K] [CharP K p] {P : ℕ[X]} (hp : P.eval 1 < radix)
    (hd : P.natDegree < d) (h : multiples p (P.eval radix) d) :
    P.map (Nat.castRingHom K) = 0 := by
  ext i
  rw [coeff_map,coeff_zero]
  apply (CharP.cast_eq_zero_iff K p (P.coeff i)).mpr
  rcases lt_or_ge i d with hl|hl
  · exact digit_p P hp h i hl
  rw [coeff_eq_zero_of_natDegree_lt (hd.trans_le hl)]
  exact dvd_zero _

theorem eval_bound (P : ℕ[X]) (hd : P.natDegree ≤ d) (x B : ℕ)
    (hx : x ≤ B) (hb : 1 ≤ B) : P.eval x ≤ P.eval 1 * B^d := by
  rw [eval_eq_sum_range,eval_eq_sum_range (p:=P) 1,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [one_pow,mul_one]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx _ |>.trans
    (Nat.pow_le_pow_right hb ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hd)))

end

end Sumsets.Spectra.IntegerFamily.Certificates
