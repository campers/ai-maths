module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

/-!
# Transfer to a principal open set

If all pairs satisfying a system of polynomial equations obey a polynomial
alternative whenever the first tuple is algebraically independent, the same
holds for all ground-field pairs outside a single polynomial zero locus in
the first tuple. The exceptional polynomial is nonzero.
-/

namespace PowerSum
open MvPolynomial

variable {ι α β : Type} (K : Type) [Field K] [CharZero K]

/-- Realize a polynomial prime ideal by a tuple in an algebraically closed
extension, using the fraction field of the quotient. -/
theorem realize_prime {σ : Type} (J : Ideal (MvPolynomial σ K)) [J.IsPrime] :
    ∃ (F : Type) (_ : Field F) (_ : CharZero F) (_ : Algebra K F) (_ : IsAlgClosed F)
      (z : σ → F), ∀ f : MvPolynomial σ K, aeval z f = 0 ↔ f ∈ J := by
  let R := MvPolynomial σ K ⧸ J
  let L := FractionRing R
  let F := AlgebraicClosure L
  let φ := (algebraMap L F).comp ((algebraMap R L).comp (Ideal.Quotient.mk J))
  let : Algebra K F := (φ.comp C).toAlgebra
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let z : σ → F := fun i ↦ φ (X i)
  have hφ : eval₂Hom (algebraMap K F) z = φ := by
    refine ringHom_ext (fun k ↦ ?_) (fun i ↦ ?_)
    · rw [eval₂Hom_C]
      rfl
    · rw [eval₂Hom_X']
  refine ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, z, fun f ↦ ?_⟩
  rw [aeval_eq_eval₂Hom, hφ]
  unfold φ
  rw [RingHom.comp_apply, RingHom.comp_apply,
      map_eq_zero_iff _ (algebraMap L F).injective,
      map_eq_zero_iff _ (IsFractionRing.injective R L), Ideal.Quotient.eq_zero_iff_mem]

/-- Pass from algebraically independent first coordinates to a principal
open subset of the input space. The second coordinates remain unrestricted.
The two families of polynomials need not be finite. -/
theorem generic_to_open
    (P : α → MvPolynomial (ι ⊕ ι) K) (Q : β → MvPolynomial (ι ⊕ ι) K)
    (h : ∀ (F : Type) [Field F] [CharZero F] [Algebra K F] [IsAlgClosed F]
      (x y : ι → F), AlgebraicIndependent K x →
        (∀ j, aeval (Sum.elim x y) (P j) = 0) →
          ∃ j, aeval (Sum.elim x y) (Q j) = 0) :
    ∃ D : MvPolynomial ι K, D ≠ 0 ∧ ∀ x y : ι → K, eval x D ≠ 0 →
      (∀ j, eval (Sum.elim x y) (P j) = 0) → ∃ j, eval (Sum.elim x y) (Q j) = 0 := by
  -- S consists of polynomials nonvanishing on the bad pairs over some
  -- principal open. It contains each Q j and each nonzero input polynomial.
  let S : Submonoid (MvPolynomial (ι ⊕ ι) K) := {
    carrier := {f | ∃ D : MvPolynomial ι K, D ≠ 0 ∧ ∀ x y : ι → K,
      eval x D ≠ 0 → (∀ j, eval (Sum.elim x y) (P j) = 0) →
        (∀ j, eval (Sum.elim x y) (Q j) ≠ 0) → eval (Sum.elim x y) f ≠ 0}
    one_mem' := ⟨1, one_ne_zero, fun _ _ _ _ _ ↦ by rw [map_one]; exact one_ne_zero⟩
    mul_mem' := by
      rintro f g ⟨D, hD, hf⟩ ⟨E, hE, hg⟩
      refine ⟨D * E, mul_ne_zero hD hE, fun x y hx hp hq ↦ ?_⟩
      rw [map_mul, mul_ne_zero_iff] at hx
      rw [map_mul]
      exact mul_ne_zero (hf x y hx.1 hp hq) (hg x y hx.2 hp hq)
  }
  by_contra hn
  let I := Ideal.span (Set.range P)
  have hd : Disjoint (I : Set (MvPolynomial (ι ⊕ ι) K)) S := by
    apply Set.disjoint_left.mpr
    rintro f hf ⟨D, hD, hs⟩
    refine hn ⟨D, hD, fun x y hx hp ↦ ?_⟩
    by_contra hq
    have hle : I ≤ RingHom.ker (eval (Sum.elim x y)) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨j, rfl⟩
      exact RingHom.mem_ker.mpr (hp j)
    exact hs x y hx hp (fun j hj ↦ hq ⟨j, hj⟩) (RingHom.mem_ker.mp (hle hf))
  -- Any prime separating I from S yields a counterexample at the generic input.
  obtain ⟨J, hJ, hIJ, hJS⟩ := Ideal.exists_le_prime_disjoint I S hd
  obtain ⟨F, _, _, _, _, z, hz⟩ := realize_prime K J
  let x : ι → F := z ∘ Sum.inl
  let y : ι → F := z ∘ Sum.inr
  have hxy : Sum.elim x y = z := by funext i; cases i <;> rfl
  have hx : AlgebraicIndependent K x := by
    apply algebraicIndependent_iff.mpr
    intro D hD
    by_contra hnD
    have hs : rename (@Sum.inl ι ι) D ∈ S := by
      refine ⟨D, hnD, fun a b ha _ _ ↦ ?_⟩
      rw [eval_rename]
      exact ha
    have hj : rename (@Sum.inl ι ι) D ∈ J := by
      apply (hz _).mp
      rw [aeval_rename]
      exact hD
    exact Set.disjoint_left.mp hJS hj hs
  have hp (j : α) : aeval (Sum.elim x y) (P j) = 0 := by
    rw [hxy]
    exact (hz _).mpr (hIJ (Ideal.subset_span (Set.mem_range_self j)))
  obtain ⟨j, hj⟩ := h F x y hx hp
  rw [hxy] at hj
  have hs : Q j ∈ S := ⟨1, one_ne_zero, fun _ _ _ _ hq ↦ hq j⟩
  exact Set.disjoint_left.mp hJS ((hz _).mp hj) hs

end PowerSum
