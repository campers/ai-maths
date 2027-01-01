module

public import Mathlib.RingTheory.ZMod.UnitsCyclic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Stabilizers at one prime power

A point stabilizer gives two subgroups of the local units: the projection
and the elements supported entirely at this coordinate. Only the second
group is controlled by equality of the full multipliers.
-/

open Finset
noncomputable section

namespace TorsionCount

abbrev UnitsAt (q : ℕ) := (ZMod q)ˣ

variable {q h : ℕ}

def Fixed (h : ℕ) (u : UnitsAt q) : Prop :=
  (h : ZMod q) * (u.val - 1) = 0

lemma fits_gcd [NeZero q] {ι : Type*} (f : ι → UnitsAt q) (hi : Function.Injective f)
    (hf : ∀ i, Fixed h (f i)) : Nat.card ι ≤ Nat.gcd h q := by
  classical
  let g : ι → {z : ZMod q // Nat.gcd h q • z = 0} := fun i ↦
    ⟨(f i).val - 1, by
      rw [← addOrderOf_dvd_iff_nsmul_eq_zero]
      apply Nat.dvd_gcd
      · rw [addOrderOf_dvd_iff_nsmul_eq_zero, nsmul_eq_mul]
        exact hf i
      · rw [addOrderOf_dvd_iff_nsmul_eq_zero, nsmul_eq_mul, ZMod.natCast_self, zero_mul]⟩
  have hg : Function.Injective g := by
    intro i j he
    exact hi (Units.ext (sub_left_inj.mp (congrArg Subtype.val he)))
  refine (Nat.card_le_card_of_injective g hg).trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact IsAddCyclic.card_nsmul_eq_zero_le (Nat.gcd_pos_of_pos_right _ (NeZero.pos q))

lemma fits_of_fixed [NeZero q] {H : Subgroup (UnitsAt q)}
    (hf : ∀ u ∈ H, Fixed h u) : Nat.card H ≤ Nat.gcd h q :=
  fits_gcd (fun u : H ↦ u.val) Subtype.val_injective (fun u ↦ hf _ u.property)

lemma principal_pow (hq : IsPrimePow q) {u : UnitsAt q}
    (hn : ¬IsUnit (u.val-1)) : u^q = 1 := by
  obtain ⟨p, k, hp, hk, rfl⟩ := hq
  have hpr := Nat.prime_iff.mpr hp
  let : NeZero p := ⟨hpr.ne_zero⟩
  let hpk := dvd_pow_self p hk.ne'
  let φ := ZMod.unitsMap hpk
  have hu : u ∈ φ.ker := by
    change φ u = 1
    apply Units.ext
    change ZMod.castHom hpk (ZMod p) u.val = 1
    rw [← sub_eq_zero, ← map_one (ZMod.castHom hpk (ZMod p)), ← map_sub]
    generalize he : u.val - 1 = x at hn ⊢
    rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff]
    by_contra h
    apply hn
    rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff hk]
    exact (hpr.coprime_iff_not_dvd.mpr h).symm
  have hc := Subgroup.card_ker_mul_card_of_surjective (ZMod.unitsMap_surjective hpk)
  rw [Nat.card_eq_fintype_card (α := UnitsAt p), Nat.card_eq_fintype_card (α := UnitsAt (p^k)),
      ZMod.card_units_eq_totient, ZMod.card_units_eq_totient,
      Nat.totient_prime hpr, Nat.totient_prime_pow hpr hk] at hc
  have he : Nat.card φ.ker = p^(k-1) := Nat.eq_of_mul_eq_mul_right (by have := hpr.two_le; omega) hc
  have hv : (⟨u, hu⟩ : φ.ker) ^ (p^k) = 1 := by
    apply orderOf_dvd_iff_pow_eq_one.mp
    exact (orderOf_dvd_natCard _).trans (he ▸ pow_dvd_pow p (Nat.sub_le k 1))
  exact congrArg Subtype.val hv

lemma cyclic_comparable {G : Type*} [Group G] [Finite G] [IsCyclic G]
    (hq : IsPrimePow q) {x y : G} (hx : x ^ q = 1) (hy : y ^ q = 1) :
    x ∈ Subgroup.zpowers y ∨ y ∈ Subgroup.zpowers x := by
  obtain ⟨p,k,hp,_,rfl⟩ := hq
  obtain ⟨a,_,ha⟩ := (Nat.dvd_prime_pow (Nat.prime_iff.mpr hp)).mp
    (orderOf_dvd_of_pow_eq_one hx)
  obtain ⟨b,_,hb⟩ := (Nat.dvd_prime_pow (Nat.prime_iff.mpr hp)).mp
    (orderOf_dvd_of_pow_eq_one hy)
  rw [← Subgroup.zpowers_le, ← Subgroup.zpowers_le (g := y),
    IsCyclic.subgroup_le_iff_card_dvd, IsCyclic.subgroup_le_iff_card_dvd,
    Nat.card_zpowers, Nat.card_zpowers, ha, hb]
  exact (le_total a b).imp (pow_dvd_pow p) (pow_dvd_pow p)

end TorsionCount
