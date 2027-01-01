module

public import PrimitiveBlocks
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

@[expose] public section

/-!
# Lower bound for ordinary orders over number fields

The lcm of the root orders of a finite-order matrix's minimal polynomial
is the matrix order. This time the point stabilizer of a witness already
fixes the corresponding primitive root.
-/

open Finset Polynomial IntermediateField
open scoped Classical MatrixGroups
noncomputable section
namespace TorsionCount

variable {F : Type*} [Field F] {n m d k : ℕ} {s : Finset F}

lemma single_witness (hp : IsPrimePow m) (hd : m ∣ s.lcm orderOf)
    (hs : s.lcm orderOf ≠ 0) :
    ∃ x ∈ s, ∃ l : ℕ, IsPrimitiveRoot (x ^ l) m := by
  obtain ⟨p,a,hpr,ha,rfl⟩ := hp
  have hp' := Nat.prime_iff.mpr hpr
  have hle := (hp'.pow_dvd_iff_le_factorization hs).mp hd
  have hn := Finset.lcm_ne_zero_iff.mp hs
  rw [Finset.factorization_lcm hn] at hle
  obtain ⟨x,hx,hlt⟩ := Finset.lt_sup_iff.mp ((Nat.sub_lt ha Nat.one_pos).trans_le hle)
  have hdiv : p^a ∣ orderOf x := by
    rw [hp'.pow_dvd_iff_le_factorization (hn x hx)]
    omega
  obtain ⟨l,hl⟩ := hdiv
  exact ⟨x,hx,l,IsPrimitiveRoot.pow (Nat.pos_of_ne_zero (hn x hx))
    (IsPrimitiveRoot.orderOf _) (hl.trans (mul_comm _ _))⟩

theorem single_allocation [CharZero F] [Normal ℚ F] (H : Subgroup Gal(F/ℚ))
    (hs : ∀ g : H, ∀ x ∈ s, g • x ∈ s) (he : s.lcm orderOf = n)
    (hn : 0 < n) : hasAllocation n H.index s.card := by
  let : ∀ i, NeZero (factor n i) := fun i ↦ ⟨(factor_prime_power i).ne_zero⟩
  have hpair := fun i : primes n ↦ single_witness (factor_prime_power i)
    ((factor_dvd i).trans (dvd_of_eq he.symm)) (ne_of_eq_of_ne he hn.ne')
  choose x hx l hz using hpair
  let χ := (character hz).comp H.subtype
  have hw : ∀ i, ∃ y ∈ s, ∃ m : ℕ, IsPrimitiveRoot (y^m) (factor n i) ∧ Acts χ i (y^m) :=
    fun i ↦ ⟨x i,hx i,l i,hz i,fun g ↦ character_acts hz i g.val⟩
  refine ⟨profile χ.range, fun i ↦ ⟨profile_pos .., profile_dvd ..⟩, ?_,
    single_count χ s hs (factor_coprime n) hw⟩
  change (∏ i, (factor n i).totient / profile χ.range i) ∣ H.index
  rw [profile_index _ (factor_coprime n), MonoidHom.range_comp, H.range_subtype]
  exact H.index_map_dvd (character_onto hz (factor_coprime n))

variable {K : Type*} [Field K]

def rootSet (P : K[X]) (E : Type*) [Field E] [Algebra K E] :=
  (P.map (algebraMap K E)).roots.toFinset

lemma rootSet_card (P : K[X]) (E : Type*) [Field E] [Algebra K E] :
    (rootSet P E).card ≤ P.natDegree :=
  (Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_map_le)

lemma ordinary_order [CharZero K] [Algebra K F] [IsAlgClosed F]
    {A : Type*} [Ring A] [Algebra K A] {x : A} (hx : orderOf x = n) (hn : 0 < n)
    (hp : minpoly K x ≠ 0) : (rootSet (minpoly K x) F).lcm orderOf = n := by
  let P := minpoly K x
  let f := algebraMap K F
  let R := rootSet P F
  have hpow (j : ℕ) : P ∣ X^j - 1 ↔ x^j = 1 := by
    rw [minpoly.dvd_iff,_root_.map_sub,_root_.map_pow,aeval_X,_root_.map_one, sub_eq_zero]
  have hd := (hpow n).mpr (hx ▸ pow_orderOf_eq_one x)
  have h : R.lcm orderOf ∣ n := by
    apply Finset.lcm_dvd
    intro a ha
    have hr := (isRoot_of_mem_roots (Multiset.mem_toFinset.mp ha)).dvd
      (Polynomial.map_dvd f hd)
    simpa only [orderOf_dvd_iff_pow_eq_one, IsRoot.def,Polynomial.map_sub,Polynomial.map_pow,
      map_X,Polynomial.map_one,eval_sub,eval_pow,eval_X,eval_one,sub_eq_zero] using hr
  apply Nat.dvd_antisymm h
  rw [← hx,orderOf_dvd_iff_pow_eq_one,← hpow,← Polynomial.map_dvd_map' f]
  let j := R.lcm orderOf
  have hj := ne_zero_of_dvd_ne_zero hn.ne' h
  have hq : (X^j - 1 : K[X]) ≠ 0 := (monic_X_pow_sub_C 1 hj).ne_zero
  have hsep : (X^n - 1 : K[X]).Separable := by
    simpa using separable_X_pow_sub_C (1 : K) (Nat.cast_ne_zero.mpr hn.ne') one_ne_zero
  rw [IsAlgClosed.dvd_iff_roots_le_roots (Polynomial.map_ne_zero hp)
    (Polynomial.map_ne_zero hq),Multiset.le_iff_subset (nodup_roots (hsep.of_dvd hd).map)]
  intro a ha
  have ha' : a ∈ R := Multiset.mem_toFinset.mpr ha
  have he := orderOf_dvd_iff_pow_eq_one.mp (Finset.dvd_lcm (f := orderOf) ha')
  rw [mem_roots (Polynomial.map_ne_zero hq),IsRoot.def,Polynomial.map_sub,Polynomial.map_pow,
    map_X,Polynomial.map_one,eval_sub,eval_pow,eval_X,eval_one,sub_eq_zero]
  exact he

variable [NumberField K]

lemma galois_closure (K : Type*) [Field K] [NumberField K] :
    IsGalois ℚ (AlgebraicClosure K) := by
  let : IsAlgClosure ℚ (AlgebraicClosure K) :=
    ⟨inferInstance,Algebra.IsAlgebraic.trans ℚ K _⟩
  infer_instance

def coefficients (K : Type*) [Field K] [NumberField K] :
    IntermediateField ℚ (AlgebraicClosure K) :=
  (IsScalarTower.toAlgHom ℚ K (AlgebraicClosure K)).fieldRange

lemma coefficient_index (K : Type*) [Field K] [NumberField K] :
    (coefficients K).fixingSubgroup.index = Module.finrank ℚ K := by
  let := galois_closure K
  rw [← finrank_eq_fixingSubgroup_index]
  exact (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom ℚ K
    (AlgebraicClosure K))).toLinearEquiv.finrank_eq.symm

lemma rootSet_stable {P : K[X]} (hp : P ≠ 0)
    (g : (coefficients K).fixingSubgroup) (x : AlgebraicClosure K)
    (hx : x ∈ rootSet P (AlgebraicClosure K)) :
    g • x ∈ rootSet P (AlgebraicClosure K) := by
  let f : Gal(AlgebraicClosure K/K) := AlgEquiv.ofCommutes g.val.toRingEquiv
    (fun x ↦ (IntermediateField.mem_fixingSubgroup_iff _ _).mp g.property _ ⟨x,rfl⟩)
  rw [rootSet,Multiset.mem_toFinset,mem_roots (Polynomial.map_ne_zero hp),
    IsRoot.def,eval_map_algebraMap] at hx ⊢
  change aeval (f x) P = 0
  rw [aeval_algHom_apply f,hx,_root_.map_zero]

lemma hasAllocation.mono (h : hasAllocation n k d) {e : ℕ} (hd : d ≤ e) :
    hasAllocation n k e := by
  obtain ⟨h,hh,hk,hs⟩ := h
  exact ⟨h,hh,hk,hs.trans hd⟩

theorem matrix_allocation (M : Matrix (Fin d) (Fin d) K)
    (hn : 0 < n) (he : orderOf M = n) : hasAllocation n (Module.finrank ℚ K) d := by
  let := galois_closure K
  have hp := minpoly.ne_zero (IsIntegral.of_finite K M)
  have h := single_allocation _ (rootSet_stable hp) (ordinary_order he hn hp) hn
  rw [coefficient_index] at h
  refine h.mono ((rootSet_card ..).trans ?_)
  have hd := natDegree_le_natDegree (minpoly.min K M M.charpoly_monic M.aeval_self_charpoly)
  rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at hd

theorem polynomial_allocation {P : K[X]} (hp : P ≠ 0)
    (hd : n ∣ torsionOrder (rootSet P (AlgebraicClosure K))) :
    hasAllocation n (Module.finrank ℚ K) P.natDegree := by
  let := galois_closure K
  have h := stable_allocation _ (rootSet_stable hp) hd
  rw [coefficient_index] at h
  exact h.mono (rootSet_card ..)

/-- Classification allowing any number field of degree exactly k. -/
theorem degree_spectrum (hn : 0 < n) (hk : 0 < k) (hd : 0 < d) :
    hasMatrix n k d ↔ hasAllocation n k d := by
  refine ⟨?_,degree_upper hn hk hd⟩
  rintro ⟨L,_,_,rfl,g,hg⟩
  exact matrix_allocation g.val hn (orderOf_units.trans hg)

end TorsionCount
