module

public import FourCoprime

@[expose] public section

namespace PowerSum
open Polynomial

private theorem integral_sum {B A : Type} [CommRing B] [Nontrivial B] [CommRing A] [Algebra B A]
    (h2 : IsUnit (2 : B)) {p q : B[X]} (hp : p.Monic) (hq : q.Monic)
    (hd : p.natDegree = q.natDegree) (x : A) (h : aeval x p + aeval x q = 0) :
    IsIntegral B x := by
  have htwo : (1 : B) + 1 = 2 := by norm_num
  have hl : (p + q).leadingCoeff = 2 := by
    rw [leadingCoeff_add_of_degree_eq (by rw [degree_eq_natDegree hp.ne_zero,
      degree_eq_natDegree hq.ne_zero, hd]) (by rw [hp, hq, htwo]; exact h2.ne_zero),
      hp, hq, htwo]
  refine ⟨C (↑(h2.unit⁻¹) : B) * (p + q), ?_, ?_⟩
  · unfold Monic
    rw [leadingCoeff_C_mul_of_isUnit (Units.isUnit _), hl]
    exact h2.val_inv_mul
  · change aeval x _ = 0
    rw [map_mul, map_add, h, mul_zero]

/-- Eliminate the second variable from two power sums. The two monic
summands have equal degree and their sum has leading coefficient 2. -/
theorem integral_pair {B A : Type} [CommRing B] [CommRing A] [Algebra B A]
    (h2 : IsUnit (2 : B)) (n : ℕ) (hn : 2 < n) (ho : Odd n ∨ 4 ∣ n)
    (x y : A) (a b : B) (ha : x^2 + y^2 = algebraMap B A a)
    (hb : x^n + y^n = algebraMap B A b) : IsIntegral B x := by
  rcases subsingleton_or_nontrivial B with h | h
  · exact ⟨0, Subsingleton.elim _ _, by simp⟩
  have hq := monic_X_pow_sub_C a (by decide : 2 ≠ 0)
  have hp := monic_X_pow_sub_C b (by omega : n ≠ 0)
  rcases ho with ho | h4
  · refine integral_sum h2 (hp.pow 2) (hq.pow n) ?_ x ?_
    · rw [hp.natDegree_pow, hq.natDegree_pow, natDegree_X_pow_sub_C,
        natDegree_X_pow_sub_C, mul_comm]
    · simp only [map_pow, map_sub, aeval_X, aeval_C, ← ha, ← hb, sub_add_cancel_left,
        neg_pow_two, ho.neg_pow, ← pow_mul, mul_comm n 2, add_neg_cancel]
  · obtain ⟨m, rfl⟩ := h4
    refine integral_sum h2 hp (hq.pow (2 * m)) ?_ x ?_
    · rw [hq.natDegree_pow, natDegree_X_pow_sub_C, natDegree_X_pow_sub_C]
      omega
    · simp only [map_pow, map_sub, aeval_X, aeval_C, ← ha, ← hb, sub_add_cancel_left,
        (even_two.mul_right m).neg_pow, ← pow_mul, show 2 * (2 * m) = 4 * m by omega,
        neg_add_cancel]

end PowerSum
