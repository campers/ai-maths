module

public import ProfileCount
public import DegreeStatement
public import TorsionLower

@[expose] public section

/-!
# A degree restriction for polynomials over any number field

The image of the subgroup fixing the coefficients has index dividing the
field degree since the full rational cyclotomic character is onto.
-/

open Finset Polynomial
open scoped Classical
noncomputable section
namespace TorsionCount

theorem profile_index {ι : Type*} [LinearOrder ι] [Fintype ι] {q : ι → ℕ}
    [∀ i, NeZero (q i)] (W : Subgroup (UnitsFamily q))
    (hc : Pairwise fun i j ↦ (q i).Coprime (q j)) :
    ∏ i, (q i).totient / profile W i = W.index := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := W))
  rw [Subgroup.index_mul_card, ← profile_prod W hc, ← prod_mul_distrib]
  change _ = Nat.card ((i : ι) → UnitsAt (q i))
  rw [Nat.card_pi]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [Nat.div_mul_cancel (profile_dvd W i), Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

variable {F : Type*} [Field F] [CharZero F] {n : ℕ} {s : Finset F}

theorem stable_allocation [Normal ℚ F] (H : Subgroup (F ≃ₐ[ℚ] F))
    (hs : ∀ g : H, ∀ x ∈ s, g • x ∈ s)
    (hd : n ∣ torsionOrder s) : hasAllocation n H.index s.card := by
  let : ∀ i, NeZero (factor n i) := fun i ↦ ⟨(factor_prime_power i).ne_zero⟩
  have hpair := fun i : primes n ↦ prime_power_of_lcm (factor_prime_power i)
    ((factor_dvd i).trans hd)
  choose x hx y hy h0 hy0 l hz using hpair
  let χ := (character hz).comp H.subtype
  have hw : ∀ i, Witness χ s i := by
    intro i
    refine ⟨x i,hx i,y i,hy i,l i,_,h0 i,?_,hz i,fun g ↦ character_acts hz i g.val⟩
    rw [← mul_pow, div_mul_cancel₀ _ (hy0 i)]
  refine ⟨profile χ.range, fun i ↦ ⟨profile_pos .., profile_dvd ..⟩, ?_,
    profile_count χ s hs (factor_coprime n) factor_prime_power hw⟩
  change (∏ i, (factor n i).totient / profile χ.range i) ∣ H.index
  rw [profile_index _ (factor_coprime n), MonoidHom.range_comp, H.range_subtype]
  exact H.index_map_dvd (character_onto hz (factor_coprime n))

lemma field_stable (K : IntermediateField ℚ F) {P : K[X]} (hp : P ≠ 0)
    (g : K.fixingSubgroup) (x : F) (hx : x ∈ fieldRoots K P) :
    g • x ∈ fieldRoots K P := by
  rw [fieldRoots, mem_erase, Multiset.mem_toFinset, mem_roots (Polynomial.map_ne_zero hp)]
    at hx ⊢
  let f := K.fixingSubgroupEquiv g
  change f x ≠ 0 ∧ (P.map (algebraMap K F)).IsRoot (f x)
  refine ⟨(_root_.map_ne_zero f).mpr hx.1, ?_⟩
  have he : aeval x P = 0 := (eval_map_algebraMap P x).symm.trans hx.2
  rw [IsRoot.def, eval_map_algebraMap, aeval_algHom_apply f, he, map_zero]

theorem field_allocation [IsGalois ℚ F] (K : IntermediateField ℚ F)
    {P : K[X]} (hp : P ≠ 0) (hn : 1 < n) (hd : n ∣ torsionOrder (fieldRoots K P)) :
    2 ≤ (fieldRoots K P).card ∧ (fieldRoots K P).card ≤ P.natDegree ∧
    hasAllocation n (Module.finrank ℚ K) (fieldRoots K P).card := by
  rw [IntermediateField.finrank_eq_fixingSubgroup_index F K]
  refine ⟨torsion_pair hn hd, ?_, stable_allocation _ (field_stable K hp) hd⟩
  refine (card_le_card (erase_subset _ _)).trans ?_
  exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_map_le)

theorem degree_lower : DegreeLower := by
  intro F _ _ _ K _ n hn P hp hd
  exact field_allocation K hp hn hd

end TorsionCount
