module

public import OrbitSum
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.FieldTheory.Normal.Basic

@[expose] public section

/-!
# The joint cyclotomic action over the rationals
-/

open Polynomial Finset
noncomputable section
namespace TorsionCount

variable {ι F : Type*} {q : ι → ℕ} [Field F] {z : ι → F}

lemma joint_primitive (hz : ∀ i, IsPrimitiveRoot (z i) (q i))
    (hc : Pairwise fun i j ↦ (q i).Coprime (q j)) (s : Finset ι) :
    IsPrimitiveRoot (∏ i ∈ s, z i) (∏ i ∈ s, q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, IsPrimitiveRoot.iff_orderOf]
    have he := IsPrimitiveRoot.iff_orderOf.mp (hz i)
    have he' := IsPrimitiveRoot.iff_orderOf.mp ih
    rw [(Commute.all _ _).orderOf_mul_eq_mul_orderOf_of_coprime, he, he']
    rw [he, he']
    exact Nat.coprime_prod_right_iff.mpr fun j hj ↦ hc (by rintro rfl; contradiction)

lemma joint_residue (hc : Pairwise fun i j ↦ (q i).Coprime (q j))
    (a : ι → ℕ) (s : Finset ι) : ∃ k : ℕ, ∀ i ∈ s, k ≡ a i [MOD q i] := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s hi ih =>
    have hco : (q i).Coprime (∏ j ∈ s, q j) :=
      Nat.coprime_prod_right_iff.mpr fun j hj ↦ hc (by rintro rfl; contradiction)
    obtain ⟨b,hb⟩ := ih
    obtain ⟨k,hk,hk'⟩ := Nat.chineseRemainder hco (a i) b
    refine ⟨k, ?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl | h
    · exact hk
    exact (hk'.of_dvd (dvd_prod_of_mem q h)).trans (hb j h)

variable [CharZero F] [Normal ℚ F]

lemma lift_coprime_exponent {x : F} {m : ℕ} (hm : 0 < m)
    (hx : IsPrimitiveRoot x m) {k : ℕ} (hk : k.Coprime m) :
    ∃ g : F ≃ₐ[ℚ] F, g x = x^k := by
  let : NeZero m := ⟨hm.ne'⟩
  have h := cyclotomic.irreducible_rat hm
  apply minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic x)
  rw [← hx.minpoly_eq_cyclotomic_of_irreducible h,
    (hx.pow_of_coprime k hk).minpoly_eq_cyclotomic_of_irreducible h]
  exact minpoly.aeval _ _

variable [∀ i, NeZero (q i)]

def character (hz : ∀ i, IsPrimitiveRoot (z i) (q i)) :
    (F ≃ₐ[ℚ] F) →* UnitsFamily q :=
  MonoidHom.pi fun i ↦ (hz i).autToPow ℚ

omit [Normal ℚ F] in
lemma character_acts (hz : ∀ i, IsPrimitiveRoot (z i) (q i)) (i : ι) :
    Acts (character hz) i (z i) :=
  fun g ↦ ((hz i).autToPow_spec ℚ g).symm

theorem character_onto [Fintype ι] (hz : ∀ i, IsPrimitiveRoot (z i) (q i))
    (hc : Pairwise fun i j ↦ (q i).Coprime (q j)) :
    Function.Surjective (character hz) := by
  intro u
  let M := ∏ i, q i
  have hm : 0 < M := prod_pos fun i _ ↦ NeZero.pos _
  let : NeZero M := ⟨hm.ne'⟩
  obtain ⟨k,hk⟩ := joint_residue hc (fun i ↦ (u i).val.val) univ
  have hco : k.Coprime M := by
    apply Nat.coprime_prod_right_iff.mpr
    intro i hi
    rw [Nat.coprime_iff_gcd_eq_one, (hk i hi).gcd_eq]
    exact ZMod.val_coe_unit_coprime (u i)
  have hj := joint_primitive hz hc univ
  obtain ⟨g,hg⟩ := lift_coprime_exponent hm hj hco
  refine ⟨g, ?_⟩
  funext i
  have hd : q i ∣ M := dvd_prod_of_mem q (mem_univ _)
  have hi : z i ^ M = 1 := (hz i).pow_eq_one_iff_dvd M |>.mpr hd
  obtain ⟨a,_,ha⟩ := hj.eq_pow_of_pow_eq_one hi
  have he : g (z i) = z i ^ (u i).val.val := by
    rw [← pow_eq_pow_of_modEq (hk i (mem_univ _)) (hz i).pow_eq_one, ← ha,
      map_pow, hg, pow_right_comm]
  exact Units.ext (ZMod.val_injective _ ((hz i).pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
    (((hz i).autToPow_spec ℚ g).trans he)))

end TorsionCount
