module

public import FourIndependent
public import FourScale
public import FourCoprime
public import FourLinear
public import FourCriterion
public import PowerOpen

@[expose] public section

/-!
# From a dimension obstruction to regularity

If no two coordinates can be independent after scaling, all nonzero
coordinate ratios are constants. Each prime over the three equations
therefore contains three independent linear forms. An associated prime
of the first two equations cannot contain such a triple.
-/

namespace PowerSum

variable {K F : Type} [Field K] [CharZero K] [IsAlgClosed K]
    [Field F] [Algebra K F]

private theorem perm_two {i j : Fin 4} (h : i ≠ j) :
    ∃ σ : Equiv.Perm (Fin 4), σ 0 = j ∧ σ 1 = i := by
  let e := Equiv.swap (0 : Fin 4) j
  have hj : e 0 = j := Equiv.swap_apply_left _ _
  have hf : 0 ≠ e.symm i := fun he => h ((e.symm_apply_eq.mp he.symm).trans hj)
  refine ⟨(Equiv.swap (1 : Fin 4) (e.symm i)).trans e, ?_, ?_⟩
  · rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (by decide) hf, hj]
  · rw [Equiv.trans_apply, Equiv.swap_apply_left, e.apply_symm_apply]

private theorem rigid_ratios (a b c : ℕ) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hg : Nat.gcd a (Nat.gcd b c) = 1)
    (hgood : ¬((Odd a ∧ Odd b ∧ Odd c) ∨ (a = 1 ∧ b = 2 ∧ c = 5)))
    (x : Fin 4 → F)
    (he : ∀ l : ℕ, l = a ∨ l = b ∨ l = c → (∑ i, x i ^ l) = 0)
    (j : Fin 4) (hj : x j ≠ 0) (i : Fin 4) :
    IsAlgebraic K (x i / x j) := by
  by_contra h
  obtain ⟨L, _, _, _, _, y, hy, hyz⟩ := scale_pair x i j hj h
  have hij : i ≠ j := by
    rintro rfl
    exact zero_ne_one (α := Fin 2) (hy.injective (show ![y i,y i] 0 = ![y i,y i] 1 from rfl))
  obtain ⟨σ,hj0,hi1⟩ := perm_two hij
  apply hgood
  refine four_independent a b c ha hab hbc hg ![y j, y i] ![y (σ 2), y (σ 3)] hy ?_
  intro l hl
  have hz := hyz l (he l hl)
  rw [← Equiv.sum_comp σ (fun t => y t ^ l), Fin.sum_univ_four, hj0, hi1] at hz
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, add_assoc] using hz

omit [CharZero K] in
private theorem alg_scalar {t : F} (ht : IsAlgebraic K t) :
    ∃ c : K, algebraMap K F c = t := by
  have hm := mem_algebraicClosure_iff.mpr ht
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure K F)] at hm
  exact hm

open MvPolynomial

/-- All primes over a nonexceptional triple contain a regular triple.
The equations in this statement have a common scale d in their degrees. -/
theorem prime_linear (a b c d : ℕ) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hd : 0 < d) (hg : Nat.gcd a (Nat.gcd b c) = 1)
    (hgood : ¬((Odd a ∧ Odd b ∧ Odd c) ∨ (a = 1 ∧ b = 2 ∧ c = 5)))
    (J : Ideal (MvPolynomial (Fin 4) K)) (hJ : J.IsPrime)
    (hu : ps (d*a) ∈ J) (hv : ps (d*b) ∈ J) (hw : ps (d*c) ∈ J) :
    ∃ u v w, u ∈ J ∧ v ∈ J ∧ w ∈ J ∧ Three u v w := by
  obtain ⟨L, _, _, _, _, z, hz⟩ := realize_prime K J
  have he (l : ℕ) (hl : l = a ∨ l = b ∨ l = c) :
      (∑ i, (z i ^ d) ^ l) = 0 := by
    have ht : ps (d*l) ∈ J := by
      rcases hl with rfl | rfl | rfl
      · exact hu
      · exact hv
      · exact hw
    simpa only [ps, map_sum, map_pow, aeval_X, pow_mul] using (hz _).mpr ht
  by_cases hzero : ∀ i, z i = 0
  · refine three_linear J 0 fun i => ⟨0, (hz _).mp ?_⟩
    simp [hzero]
  obtain ⟨j, hj⟩ := not_forall.mp hzero
  apply three_linear J j
  intro i
  have h := rigid_ratios (K := K) a b c ha hab hbc hg hgood (fun i => z i ^ d) he j
    (pow_ne_zero d hj) i
  rw [← div_pow] at h
  obtain ⟨k, hk⟩ := alg_scalar (IsAlgebraic.of_pow hd h)
  refine ⟨k, (hz _).mp ?_⟩
  rw [map_sub, map_mul, aeval_C, aeval_X, aeval_X, hk, div_mul_cancel₀ _ hj, sub_self]

end PowerSum
