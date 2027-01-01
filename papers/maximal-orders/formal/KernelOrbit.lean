module

public import OrbitPrice
public import Mathlib.GroupTheory.GroupAction.Quotient

@[expose] public section

/-!
# Counting a point orbit in two stages
-/

open MulAction Finset
noncomputable section
namespace TorsionCount

variable {G U F : Type*} [Group G] [CommGroup U] (χ : G →* U)

def imageStab [MulAction G F] (x : F) := (stabilizer G x).map χ

def kerSize [MulAction G F] (x : F) := (stabilizer χ.ker x).index

section
variable [MulAction G F]

lemma imageStab_smul (g : G) (x : F) : imageStab χ (g • x) = imageStab χ x := by
  unfold imageStab
  rw [stabilizer_smul_eq_stabilizer_map_conj, Subgroup.map_map]
  have he : χ.comp (MulAut.conj g).toMonoidHom = χ := by
    ext a
    simp
  rw [he]

variable [Finite U]

lemma kernel_index (H : Subgroup G) :
    H.relIndex χ.ker * (H ⊔ χ.ker).index = H.index := by
  apply Nat.eq_of_mul_eq_mul_right (show 0 < χ.ker.index by rw [Subgroup.index_ker]; exact Nat.card_pos)
  rw [mul_right_comm, ← Subgroup.index_inf, inf_comm, Subgroup.index_inf,
    mul_right_comm, ← Subgroup.relIndex_sup_right H χ.ker,
    Subgroup.relIndex_mul_index le_sup_right, mul_comm]

lemma orbit_count (x : F) :
    kerSize χ x * (imageStab χ x).index = χ.range.index * (orbit G x).ncard := by
  unfold imageStab
  rw [Subgroup.index_map, ← mul_assoc, mul_comm _ χ.range.index, ← index_stabilizer]
  exact congrArg (χ.range.index * ·) (kernel_index χ (stabilizer G x))

lemma kerSize_pos (x : F) (hs : (orbit G x).Finite) : 0 < kerSize χ x := by
  apply Nat.pos_of_mul_pos_right (b := (imageStab χ x).index)
  rw [orbit_count]
  exact Nat.mul_pos Subgroup.index_pos ((Set.ncard_pos hs).mpr ⟨x,mem_orbit_self x⟩)

lemma kerSize_smul (g : G) (x : F) : kerSize χ (g • x) = kerSize χ x := by
  apply Nat.eq_of_mul_eq_mul_right (Subgroup.index_pos (H := imageStab χ x))
  rw [orbit_count, ← imageStab_smul χ g x, orbit_count, orbit_smul]

end

section
variable [Field F] [MulSemiringAction G F]

lemma kerSize_pow_dvd (x : F) (l : ℕ) : kerSize χ (x^l) ∣ kerSize χ x := by
  apply Subgroup.index_dvd_of_le
  intro g hg
  change g.val • (x^l) = x^l
  rw [smul_pow', show g.val • x = x from hg]

lemma kerSize_mul_fixed {z : F} (hz : z ≠ 0) (hf : ∀ g ∈ χ.ker, g • z = z)
    (x : F) : kerSize χ (z*x) = kerSize χ x := by
  have he : stabilizer χ.ker (z*x) = stabilizer χ.ker x := by
    ext g
    change g.val • (z*x) = z*x ↔ g.val • x = x
    rw [smul_mul', hf g.val g.property, mul_right_inj' hz]
  unfold kerSize
  rw [he]

lemma permuting_power {s : Finset F} (hs : ∀ a ∈ s, a ≠ 0)
    {z : F} (hz : z ≠ 0) (hp : ∀ a ∈ s, z*a ∈ s) : z^s.card = 1 := by
  classical
  have hi : Function.Injective (fun a ↦ z*a) := mul_right_injective₀ hz
  have he : s.image (fun a ↦ z*a) = s :=
    eq_of_subset_of_card_le (image_subset_iff.mpr hp) (card_image_of_injective s hi).ge
  have hprod : ∏ a ∈ s, z*a = ∏ a ∈ s, a := by
    exact (prod_image (f := id) hi.injOn).symm.trans (congrArg (fun t ↦ ∏ a ∈ t, a) he)
  rw [prod_mul_distrib, prod_const] at hprod
  exact mul_left_inj' (prod_ne_zero_iff.mpr hs) |>.mp (hprod.trans (one_mul _).symm)

variable [Finite U]

/-- If two lifts of the same multiplier send a point to values that
differ by a fixed factor, the order of the factor divides the size
of the point's kernel orbit. -/
theorem lift_power {x z : F} (hx : x ≠ 0) (hz : z ≠ 0)
    (hf : ∀ g ∈ χ.ker, g • z = z) {a b : G} (he : χ a = χ b)
    (he' : a • x = z * (b • x)) : z^(kerSize χ x) = 1 := by
  classical
  let s := orbit χ.ker (b • x)
  rw [← kerSize_smul χ b x, kerSize, index_stabilizer]
  by_cases hs : s.Infinite
  · rw [hs.ncard, pow_zero]
  replace hs : s.Finite := Set.not_infinite.mp hs
  rw [Set.ncard_eq_toFinset_card s hs]
  refine permuting_power ?_ hz ?_
  · intro v hv
    rw [Set.Finite.mem_toFinset] at hv
    obtain ⟨g, rfl⟩ := hv
    change g.val • b • x ≠ 0
    intro h
    apply hx
    apply MulAction.injective b
    apply MulAction.injective g.val
    simpa only [smul_zero] using h
  intro v hv
  rw [Set.Finite.mem_toFinset] at hv ⊢
  obtain ⟨g, rfl⟩ := hv
  have hk : a*b⁻¹ ∈ χ.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, he, mul_inv_cancel]
  refine ⟨g * (⟨a*b⁻¹,hk⟩ : χ.ker), ?_⟩
  change (g.val * (a*b⁻¹)) • b • x = z * (g.val • b • x)
  rw [mul_smul, mul_smul, inv_smul_smul, he', smul_mul', hf _ g.property]

end
end TorsionCount
