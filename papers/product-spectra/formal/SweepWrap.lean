module

public import SweepDigits
public import Mathlib.Algebra.Polynomial.BigOperators

/-! Binomial reduction, including the size needed to prevent carries. -/

public section
namespace Sumsets.Spectra.IntegerFamily.Certificates
open Polynomial

noncomputable section

variable {d g : ℕ} {U : ℕ[X]}

@[expose] def wrap (d g : ℕ) (U : ℕ[X]) : ℕ[X] :=
  ∑ i ∈ U.support, C (U.coeff i * g^(i/d))*X^(i%d)

theorem short (hd : 0 < d) : (wrap d g U).natDegree < d := by
  suffices (wrap d g U).natDegree ≤ d-1 by omega
  rw [wrap]
  apply natDegree_sum_le_of_forall_le
  intro i _
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_X_pow]
  have := Nat.mod_lt i hd
  omega

theorem eval_wrap {R : Type*} [CommSemiring R] (f : ℕ →+* R) {y : R} (h : y^d = f g) :
    (wrap d g U).eval₂ f y = U.eval₂ f y := by
  rw [wrap,eval₂_finsetSum,eval₂_eq_sum,sum_def]
  apply Finset.sum_congr rfl
  intro i _
  rw [eval₂_mul,eval₂_C,eval₂_pow,eval₂_X,map_mul,map_pow,← h,← pow_mul,
    mul_assoc,← pow_add,add_comm (d*(i/d)),Nat.mod_add_div]

theorem wrap_bound (hd : 0 < d) (hg : g ≤ 65536) (hu : U.natDegree ≤ d*10) :
    (wrap d g U).eval 1 ≤ U.eval 1 * 65536^10 := by
  rw [wrap,eval_finsetSum,eval_eq_sum (p:=U),sum_def,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [eval_mul,eval_C,eval_pow,eval_X,one_pow,one_pow,mul_one,mul_one]
  have h : i ≤ d*10 := (le_natDegree_of_mem_supp i hi).trans hu
  have hh : i/d ≤ 10 := by
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hd]
    omega
  exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hg _).trans
    (Nat.pow_le_pow_right (by decide) hh))

theorem wrap_mod (hg : g ≤ radix^d) :
    (wrap d g U).eval radix ≡ U.eval radix [MOD radix^d-g] := by
  let c := radix^d-g
  let f := Nat.castRingHom (ZMod c)
  have hy : (f radix)^d = f g := by
    rw [← map_pow]
    apply (ZMod.natCast_eq_natCast_iff _ _ c).mpr
    have hc : radix^d = g+c := (Nat.add_sub_of_le hg).symm
    change radix^d % c = g % c
    rw [hc,Nat.add_mod_right]
  have h := eval_wrap (U:=U) f hy
  rw [eval₂_at_apply,eval₂_at_apply] at h
  exact (ZMod.natCast_eq_natCast_iff _ _ c).mp h

theorem exact_wrap (hd : 0 < d) (hg : g ≤ 65536) (hu : U.natDegree ≤ d*10)
    (hx : U.eval 1 ≤ (2^20)^11) :
    (wrap d g U).eval radix = U.eval radix % (radix^d-g) ∧
    (wrap d g U).eval 1 < radix := by
  have hconst : (2^20)^11*65536^10 + 65536 < radix := by decide
  have hb := (wrap_bound hd hg hu).trans (Nat.mul_le_mul_right _ hx)
  have h₁ := short (g:=g) (U:=U) hd
  have h₂ := eval_bound (wrap d g U) (d:=d-1) (by omega) radix radix le_rfl (by decide)
  have hr : (wrap d g U).eval radix + g < radix^d := by
    have hr : radix^(d-1) * radix = radix^d := by
      rw [← pow_succ,Nat.sub_add_cancel hd]
    calc
      _ ≤ ((wrap d g U).eval 1 + g)*radix^(d-1) := by
        rw [Nat.add_mul]
        exact Nat.add_le_add h₂ (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < radix)))
      _ < radix * radix^(d-1) :=
        Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by decide : 0 < radix))
      _ = _ := (mul_comm _ _).trans hr
  have h := wrap_mod (U:=U) (g:=g) (d:=d) (by omega)
  exact ⟨(Nat.mod_eq_of_lt (by omega : (wrap d g U).eval radix < radix^d-g)).symm.trans h,
    by omega⟩

end

end Sumsets.Spectra.IntegerFamily.Certificates
