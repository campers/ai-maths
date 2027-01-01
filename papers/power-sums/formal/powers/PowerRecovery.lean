module

public import PowerGeneral
public import PowerOpen
public import Mathlib.Algebra.MvPolynomial.Funext

@[expose] public section

/-!
# From a geometric generic fibre to general inputs

The exceptional polynomial only concerns the first tuple. The competing
tuple is arbitrary, including tuples with zero or repeated entries.
-/

namespace PowerSum
open MvPolynomial

variable {ι K : Type} [Fintype ι] [Field K]

private theorem distinct_open (ι K : Type) [Fintype ι] [Field K] :
    ∃ D : MvPolynomial ι K, D ≠ 0 ∧ ∀ x : ι → K, eval x D ≠ 0 → Function.Injective x := by
  classical
  let d : ι → ι → MvPolynomial ι K := fun i j => if i = j then 1 else X i - X j
  refine ⟨∏ i, ∏ j, d i j, ?_, ?_⟩
  · refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j _ => ?_
    unfold d
    split
    · exact one_ne_zero
    · exact sub_ne_zero.mpr (X_injective.ne ‹i ≠ j›)
  · intro x hx i j he
    simp only [map_prod, Finset.prod_ne_zero_iff, Finset.mem_univ, forall_true_left] at hx
    by_contra hne
    exact hx i j (by simp [d, hne, he])

omit [Field K] in
private theorem perm_of_matches {w x y : ι → K} (hxi : Function.Injective x)
    (h : ∀ i, ∃ j, w i = w j ∧ x i = y j) :
    ∃ σ : Equiv.Perm ι, (∀ i, w i = w (σ i)) ∧ ∀ i, y i = x (σ i) := by
  choose f hf using h
  have hfi : Function.Injective f := by
    intro i j hij
    exact hxi ((hf i).2.trans (hij ▸ (hf j).2.symm))
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfi)
  have hh (i : ι) : w (e.symm i) = w i ∧ x (e.symm i) = y i := by
    have t : w (e.symm i) = w (e (e.symm i)) ∧ x (e.symm i) = y (e (e.symm i)) := hf _
    rwa [e.apply_symm_apply] at t
  exact ⟨e.symm, fun i => (hh i).1.symm, fun i => (hh i).2.symm⟩

variable [Nonempty ι] [CharZero K] [IsAlgClosed K]

private theorem open_match (A : Finset ℕ) (hp : ∀ k ∈ A, 0 < k)
    (hcard : Fintype.card ι < A.card) (hgcd : A.gcd id = 1)
    (w : ι → K) (hw : ∀ i, w i ≠ 0) (hs : Separated w) (i : ι) :
    ∃ D : MvPolynomial ι K, D ≠ 0 ∧ ∀ x y : ι → K, eval x D ≠ 0 →
      (∀ k ∈ A, (∑ t, w t * x t ^ k) = ∑ t, w t * y t ^ k) →
      ∃ j, w i = w j ∧ x i = y j := by
  let P : ↥A → MvPolynomial (ι ⊕ ι) K := fun k =>
    (∑ t, C (w t) * X (Sum.inl t) ^ k.val) - ∑ t, C (w t) * X (Sum.inr t) ^ k.val
  let Q : {j // w i = w j} → MvPolynomial (ι ⊕ ι) K :=
    fun j => X (Sum.inl i) - X (Sum.inr j.val)
  have h (F : Type) [Field F] [CharZero F] [Algebra K F] [IsAlgClosed F]
      (x y : ι → F) (hx : AlgebraicIndependent K x)
      (he : ∀ k, aeval (Sum.elim x y) (P k) = 0) :
      ∃ j, aeval (Sum.elim x y) (Q j) = 0 := by
    simp only [P, map_sub, map_sum, map_mul, map_pow, aeval_X, aeval_C, Sum.elim_inl,
      Sum.elim_inr, sub_eq_zero] at he
    obtain ⟨j, hwj, hj⟩ :=
      generic_match A hp hcard hgcd w hw hs x y hx (fun k hk => he ⟨k, hk⟩) i
    exact ⟨⟨j, hwj⟩, by simp only [Q, map_sub, aeval_X, Sum.elim_inl,
      Sum.elim_inr, sub_eq_zero, hj]⟩
  obtain ⟨D, hD, hd⟩ := generic_to_open K P Q h
  refine ⟨D, hD, fun x y hx he => ?_⟩
  have he' (k : ↥A) : eval (Sum.elim x y) (P k) = 0 := by
    simpa only [P, map_sub, map_sum, map_mul, map_pow, eval_X, eval_C, Sum.elim_inl,
      Sum.elim_inr, sub_eq_zero] using he k.val k.property
  obtain ⟨j, hj⟩ := hd x y hx he'
  exact ⟨j.val, j.property, by simpa only [Q, map_sub, eval_X, Sum.elim_inl,
    Sum.elim_inr, sub_eq_zero] using hj⟩

/-- Generic recovery for a separated list of nonzero weights in any
algebraically closed field of characteristic zero. -/
theorem separated_recovery (A : Finset ℕ) (hp : ∀ k ∈ A, 0 < k)
    (hcard : Fintype.card ι < A.card) (hgcd : A.gcd id = 1)
    (w : ι → K) (hw : ∀ i, w i ≠ 0) (hs : Separated w) :
    ∃ D : MvPolynomial ι K, D ≠ 0 ∧ (∃ x : ι → K, eval x D ≠ 0) ∧
      ∀ x : ι → K, eval x D ≠ 0 → Function.Injective x ∧ ∀ y : ι → K,
        (∀ k ∈ A, (∑ i, w i * x i ^ k) = ∑ i, w i * y i ^ k) ↔
          ∃ σ : Equiv.Perm ι, (∀ i, w i = w (σ i)) ∧ ∀ i, y i = x (σ i) := by
  classical
  obtain ⟨E, hE, hd⟩ := distinct_open ι K
  choose B hB hh using open_match A hp hcard hgcd w hw hs
  let D := E * ∏ i, B i
  have hD : D ≠ 0 := mul_ne_zero hE (Finset.prod_ne_zero_iff.mpr fun i _ => hB i)
  refine ⟨D, hD, ?_, fun x hx => ?_⟩
  · by_contra! hall
    exact hD (MvPolynomial.funext fun x => (hall x).trans (map_zero _).symm)
  · simp only [D, map_mul, map_prod, ne_eq, mul_eq_zero, not_or] at hx
    have hxi := hd x hx.1
    refine ⟨hxi, fun y => ⟨fun he => perm_of_matches hxi ?_, ?_⟩⟩
    · intro i
      exact hh i x y (Finset.prod_ne_zero_iff.mp hx.2 i (Finset.mem_univ _)) he
    · rintro ⟨σ, hσ, hy⟩ k _
      rw [← Equiv.sum_comp σ (fun i => w i * x i ^ k)]
      exact Finset.sum_congr rfl fun i _ => by rw [hy, hσ i]

end PowerSum
