module

public import DegreeLower
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.NumberTheory.PrimesCongruentOne

@[expose] public section

/-!
# Fitting the local orders into a field of exactly the prescribed degree

Work in a cyclotomic field containing all witnesses whose degree is a
multiple of k. After imposing the coordinate restrictions, pass to a
subgroup of the remaining index. This last step can only reduce the
degrees of the primitive roots.
-/

open Finset Polynomial IntermediateField IsCyclotomicExtension
open scoped Classical
noncomputable section
namespace TorsionCount

lemma refine_index {G : Type*} [Group G] [Finite G]
    (hc : ∀ g h : G, g*h = h*g) (H : Subgroup G) {k : ℕ} (h : H.index ∣ k)
    (hk : k ∣ Nat.card G) : ∃ J : Subgroup G, J ≤ H ∧ J.index = k := by
  obtain ⟨d,rfl⟩ := h
  rw [← H.index_mul_card] at hk
  have hd : d ∣ Nat.card H := (mul_dvd_mul_iff_left (Subgroup.index_pos (H := H)).ne').mp hk
  let : CommGroup H := { (inferInstance : Group H) with
    mul_comm := fun a b ↦ Subtype.ext (hc _ _) }
  obtain ⟨J,he,_⟩ := Group.IsNilpotent.exists_normal_index_eq_of_dvd_card hd
  refine ⟨J.map H.subtype, Subgroup.map_subtype_le J, ?_⟩
  rw [Subgroup.index_map_subtype,he,mul_comm]

variable {ι : Type*} [Fintype ι] {q : ι → ℕ} [∀ i, NeZero (q i)]

lemma index_product (U : ∀ i, Subgroup (UnitsAt (q i))) :
    (Subgroup.pi Set.univ U).index = ∏ i, (q i).totient / Nat.card (U i) := by
  let e : Subgroup.pi Set.univ U ≃ (∀ i, U i) :=
    { toFun := fun u i ↦ ⟨u.val i, (Subgroup.mem_pi Set.univ).mp u.property i trivial⟩
      invFun := fun x ↦ ⟨fun i ↦ (x i).val, fun i _ ↦ (x i).property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := Subgroup.pi Set.univ U))
  rw [Subgroup.index_mul_card,Nat.card_congr e,Nat.card_pi,Nat.card_pi,← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  have he : Nat.card (UnitsAt (q i)) = (q i).totient := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  rw [← he, Nat.div_mul_cancel (Subgroup.card_subgroup_dvd_card _)]

variable {F : Type*} [Field F] [CharZero F] [FiniteDimensional ℚ F] [IsGalois ℚ F]
  {z : ι → F}

lemma exact_field (hcomm : ∀ a b : Gal(F/ℚ), a*b = b*a)
    (hz : ∀ i, IsPrimitiveRoot (z i) (q i))
    (hc : Pairwise fun i j ↦ (q i).Coprime (q j))
    {k : ℕ} (hk : k ∣ Module.finrank ℚ F)
    (U : ∀ i, Subgroup (UnitsAt (q i)))
    (hu : (∏ i, (q i).totient / Nat.card (U i)) ∣ k) :
    ∃ K : IntermediateField ℚ F, Module.finrank ℚ K = k ∧
      ∀ i, ((hz i).autToPow K).range ≤ U i := by
  let H := (Subgroup.pi Set.univ U).comap (character hz)
  have hi : H.index ∣ k := by
    rwa [show H.index = _ from Subgroup.index_comap_of_surjective _ (character_onto hz hc),
      index_product]
  rw [← IsGalois.card_aut_eq_finrank] at hk
  obtain ⟨J,hJ,he⟩ := refine_index hcomm H hi hk
  let K := fixedField J
  have hfix : K.fixingSubgroup = J := fixingSubgroup_fixedField J
  refine ⟨K, by rw [finrank_eq_fixingSubgroup_index F K,hfix,he],?_⟩
  rintro i _ ⟨σ,rfl⟩
  let g := σ.restrictScalars ℚ
  have hg : g ∈ J := by
    rw [← hfix, IntermediateField.mem_fixingSubgroup_iff]
    exact fun x hx ↦ σ.commutes ⟨x,hx⟩
  have heq : (hz i).autToPow K σ = character hz g i := by
    apply Units.ext
    apply ZMod.val_injective
    exact (hz i).pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
      (((hz i).autToPow_spec K σ).trans ((hz i).autToPow_spec ℚ g).symm)
  rw [heq]
  exact (Subgroup.mem_pi Set.univ).mp (hJ hg) i trivial

omit [FiniteDimensional ℚ F] [IsGalois ℚ F] [CharZero F] in
lemma root_degree {L : Type*} [Field L] [Algebra L F] [IsGalois L F]
    {a : F} {m : ℕ} [NeZero m] (ha : IsPrimitiveRoot a m)
    {U : Subgroup (UnitsAt m)} (hu : (ha.autToPow L).range ≤ U) :
    Module.finrank L L⟮a⟯ ≤ Nat.card U := by
  have hl : (ha.autToPow L).ker ≤ (L⟮a⟯).fixingSubgroup := by
    intro g hg
    have he : g a = a := by
      have hh := ha.autToPow_spec L g
      rw [MonoidHom.mem_ker.mp hg, ← map_one (ha.autToPow L)] at hh
      exact hh.symm.trans (ha.autToPow_spec L 1)
    have he' : g.toAlgHom.comp (L⟮a⟯).val = (L⟮a⟯).val := by
      apply IntermediateField.adjoin_algHom_ext
      intro x hx
      obtain rfl := Set.mem_singleton_iff.mp hx
      exact he
    rw [IntermediateField.mem_fixingSubgroup_iff]
    exact fun x hx ↦ DFunLike.congr_fun he' ⟨x,hx⟩
  rw [finrank_eq_fixingSubgroup_index F]
  have hd := Subgroup.index_dvd_of_le hl
  rw [Subgroup.index_ker] at hd
  exact (Nat.le_of_dvd Nat.card_pos hd).trans
    (Nat.card_le_card_of_injective (Subgroup.inclusion hu) (Subgroup.inclusion_injective hu))

lemma expense_mono {a b : ℕ} (h : a ≤ b) : expense a ≤ expense b := by
  unfold expense
  split_ifs <;> omega

theorem roots_of_profile {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    {h : primes n → ℕ} (hd : ∀ i, 0 < h i ∧ h i ∣ (factor n i).totient)
    (hprod : (∏ i, (factor n i).totient / h i) ∣ k) :
    ∃ (E : Type) (_ : Field E) (_ : CharZero E) (_ : FiniteDimensional ℚ E)
      (K : IntermediateField ℚ E), Module.finrank ℚ K = k ∧
      ∃ z : primes n → E, (∀ i, IsPrimitiveRoot (z i) (factor n i)) ∧
        ∀ i, Module.finrank K K⟮z i⟯ ≤ h i := by
  obtain ⟨p,hp,_,he⟩ := Nat.exists_prime_gt_modEq_one n hk.ne'
  let m := n*p
  have hm : 0 < m := mul_pos hn hp.pos
  let : NeZero m := ⟨hm.ne'⟩
  let E := CyclotomicField m ℚ
  let : IsCyclotomicExtension {m} ℚ E := CyclotomicField.isCyclotomicExtension m ℚ
  let : NumberField E := inferInstanceAs (NumberField (CyclotomicField m ℚ))
  let : IsGalois ℚ E := IsCyclotomicExtension.isGalois {m} ℚ E
  have hdeg : k ∣ Module.finrank ℚ E := by
    rw [IsCyclotomicExtension.finrank E (cyclotomic.irreducible_rat hm)]
    refine dvd_trans ?_ (Nat.totient_dvd_of_dvd (dvd_mul_left p n))
    rw [Nat.totient_prime hp]
    exact (Nat.modEq_iff_dvd' hp.one_lt.le).mp he.symm
  have hcomm : ∀ a b : Gal(E/ℚ), a*b = b*a := by
    intro a b
    let e := autEquivPow E (cyclotomic.irreducible_rat hm)
    exact e.injective ((e.map_mul a b).trans ((mul_comm _ _).trans (e.map_mul b a).symm))
  let : ∀ i, NeZero (factor n i) := fun i ↦ ⟨(factor_prime_power i).ne_zero⟩
  have hex (i : primes n) : ∃ x : E, IsPrimitiveRoot x (factor n i) := by
    obtain ⟨l,hl⟩ := (factor_dvd i).trans (dvd_mul_right n p)
    exact ⟨_, (zeta_spec m ℚ E).pow hm (hl.trans (mul_comm _ l))⟩
  choose z hz using hex
  have hsub (i : primes n) : ∃ U : Subgroup (UnitsAt (factor n i)), Nat.card U = h i := by
    have hd' : h i ∣ Nat.card (UnitsAt (factor n i)) := by
      rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient]
      exact (hd i).2
    obtain ⟨U,hU,_⟩ := Group.IsNilpotent.exists_normal_card_eq_of_dvd_card hd'
    exact ⟨U,hU⟩
  choose U hU using hsub
  have hu : (∏ i, (factor n i).totient / Nat.card (U i)) ∣ k := by
    simp_rw [hU]
    exact hprod
  obtain ⟨K,hK,hg⟩ := exact_field hcomm hz (factor_coprime n) hdeg U hu
  exact ⟨E,inferInstance,inferInstance,inferInstance,K,hK,z,hz,
    fun i ↦ (root_degree (hz i) (hg i)).trans_eq (hU i)⟩

theorem degree_witness {n k d : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hh : hasAllocation n k d) :
    ∃ (E : Type) (_ : Field E) (_ : CharZero E) (_ : FiniteDimensional ℚ E)
      (K : IntermediateField ℚ E), Module.finrank ℚ K = k ∧
      ∃ z : primes n → E, (∀ i, IsPrimitiveRoot (z i) (factor n i)) ∧
        (∑ i, expense (Module.finrank K K⟮z i⟯)) ≤ d := by
  obtain ⟨h,hd,hprod,hsum⟩ := hh
  obtain ⟨E,_,_,_,K,he,z,hz,hle⟩ := roots_of_profile hn hk (h := h) hd hprod
  exact ⟨E,inferInstance,inferInstance,inferInstance,K,he,z,hz,
    (sum_le_sum fun i _ ↦ expense_mono (hle i)).trans hsum⟩

end TorsionCount
