module

public import LocalUnits

@[expose] public section

noncomputable section
namespace TorsionCount

open Finset

variable {q h : ℕ}

def Cross (h : ℕ) (A B : Subgroup (UnitsAt q)) : Prop :=
  ∀ u ∈ A, ∀ v ∈ B, (h : ZMod q) * (u.val - 1) * (v.val - 1) = 0

lemma Cross.symm {A B : Subgroup (UnitsAt q)} (hp : Cross h A B) : Cross h B A := by
  intro u hu v hv
  rw [mul_right_comm]
  exact hp v hv u hu

/-- Two subgroups whose intersection has trivial action modulo the overlap.
Their restrictions to a cyclic principal subgroup are comparable. -/
lemma nested {A B C : Subgroup (UnitsAt q)} [IsCyclic C]
    (hq : IsPrimePow q) (he : ∀ u ∈ A, u ∈ B → Fixed h u)
    (ha : ∀ u ∈ A, u^q = 1) (hb : ∀ u ∈ B, u^q = 1) :
    (∀ u ∈ A, u ∈ C → Fixed h u) ∨ (∀ u ∈ B, u ∈ C → Fixed h u) := by
  let : NeZero q := ⟨hq.ne_zero⟩
  by_contra! hno
  obtain ⟨⟨x, hx, hxc, hxf⟩, y, hy, hyc, hyf⟩ := hno
  have h1 : (⟨x, hxc⟩ : C)^q = 1 := Subtype.ext (ha _ hx)
  have h2 : (⟨y, hyc⟩ : C)^q = 1 := Subtype.ext (hb _ hy)
  rcases cyclic_comparable hq h1 h2 with hxy|hyx
  · apply hxf
    exact he _ hx ((Subgroup.zpowers_le_of_mem (H := B.comap C.subtype) hy) hxy)
  · apply hyf
    exact he _ ((Subgroup.zpowers_le_of_mem (H := A.comap C.subtype) hx) hyx) hy

lemma mod_four_cyclic {k : ℕ} (hk : 2 ≤ k) (hd : 4 ∣ 2^k) :
    IsCyclic (ZMod.unitsMap hd).ker := by
  have hker := Subgroup.card_ker_mul_card_of_surjective (ZMod.unitsMap_surjective hd)
  rw [Nat.card_eq_fintype_card (α := UnitsAt 4), ZMod.card_units_eq_totient,
    Nat.card_eq_fintype_card (α := UnitsAt (2^k)), ZMod.card_units_eq_totient,
    Nat.totient_prime_pow Nat.prime_two (by omega),
    show Nat.totient 4 = 2 from rfl] at hker
  have h : Subgroup.zpowers (ZMod.unitFive : UnitsAt (2^k)) = (ZMod.unitsMap hd).ker := by
    apply Subgroup.eq_of_le_of_card_ge
    · rw [Subgroup.zpowers_le, MonoidHom.mem_ker]
      exact (ZMod.unitsMap_unitFive (m := 2) hd).trans (ZMod.unitFive_eq_one le_rfl)
    rw [Nat.card_zpowers, ZMod.orderOf_unitFive]
    have hx : k-1 = k-2+1 := by omega
    rw [hx, pow_succ] at hker
    omega
  rw [← h]
  infer_instance

lemma mod_four_small {k : ℕ} (hd : 4 ∣ 2^k) {A : Subgroup (UnitsAt (2^k))}
    (hA : ∀ u ∈ A, u ∈ (ZMod.unitsMap hd).ker → Fixed h u) :
    Nat.card A ≤ 2 * Nat.gcd h (2^k) := by
  let f := (ZMod.unitsMap hd).comp A.subtype
  have hm : Nat.card f.range ≤ 2 := by
    refine f.range.card_le_card_group.trans ?_
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    decide
  have hk : Nat.card f.ker ≤ Nat.gcd h (2^k) :=
    fits_gcd (fun x : f.ker ↦ x.val.val) (Subtype.val_injective.comp Subtype.val_injective)
      (fun x ↦ hA _ x.val.property x.property)
  rw [← Subgroup.card_ker_mul_card_range f, mul_comm]
  exact Nat.mul_le_mul hm hk

lemma mod_four_cancel {k : ℕ} (hd : 4 ∣ 2^k) {u : UnitsAt (2^k)}
    (hu : u ∉ (ZMod.unitsMap hd).ker) {w : ZMod (2^k)}
    (hw : w * (u.val - 1) = 0) : 2*w = 0 := by
  let z := (u.val - 1).val
  have hz : (z : ZMod (2^k)) = u.val - 1 := ZMod.natCast_zmod_val _
  have hn : ¬4 ∣ z := by
    intro ha
    apply hu
    rw [MonoidHom.mem_ker]
    apply Units.ext
    change ZMod.castHom hd (ZMod 4) u.val = 1
    rw [← sub_eq_zero, ← map_one (ZMod.castHom hd (ZMod 4)), ← map_sub,
      ← hz, map_natCast, ZMod.natCast_eq_zero_iff]
    exact ha
  have inv (z : ℕ) (he : ¬2 ∣ z) : IsUnit (z : ZMod (2^k)) := by
    rw [ZMod.isUnit_iff_coprime]
    exact ((Nat.prime_two.coprime_iff_not_dvd.mpr he).symm).pow_right _
  rw [← hz] at hw
  by_cases h2 : 2 ∣ z
  · obtain ⟨l, hl⟩ := h2
    have hu' := inv l (by
      intro h'
      exact hn (hl ▸ Nat.mul_dvd_mul_left 2 h'))
    rw [hl, Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc, mul_comm w] at hw
    exact hu'.mul_right_cancel (hw.trans (zero_mul _).symm)
  · have he : w = 0 := (inv _ h2).mul_right_cancel (hw.trans (zero_mul _).symm)
    rw [he, mul_zero]

lemma dyadic_half {k : ℕ} (hk : 2 ≤ k) (hd : 4 ∣ 2^k)
    {A B : Subgroup (UnitsAt (2^k))}
    (hp : Cross h A B) (he : ∀ u ∈ A, u ∈ B → Fixed h u)
    (ha : ∀ u ∈ A, u^(2^k) = 1) (hb : ∀ u ∈ B, u^(2^k) = 1)
    (hbad : ¬∀ u ∈ B, Fixed h u) :
    Nat.card A ≤ 2 * Nat.gcd h (2^k) := by
  let : IsCyclic (ZMod.unitsMap hd).ker := mod_four_cyclic hk hd
  rcases nested (C := (ZMod.unitsMap hd).ker) ⟨2,k,Nat.prime_iff.mp Nat.prime_two,by omega,rfl⟩
      he ha hb with hA|hB
  · exact mod_four_small hd hA
  push Not at hbad
  obtain ⟨v, hv, hnv⟩ := hbad
  have hv' : v ∉ (ZMod.unitsMap hd).ker := fun hx ↦ hnv (hB _ hv hx)
  have hfix : ∀ u ∈ A, Fixed (2*h) u := by
    intro u hu
    unfold Fixed
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
    exact mod_four_cancel hd hv' (hp _ hu _ hv)
  refine (fits_of_fixed hfix).trans ?_
  rw [← Nat.gcd_mul_left]
  exact Nat.le_of_dvd (by positivity) (Nat.gcd_dvd_gcd_of_dvd_right _ (dvd_mul_left _ _))

end TorsionCount
