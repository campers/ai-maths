module

public import KernelOrbit
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

@[expose] public section

/-!
# Multipliers of two point stabilizers

The commutator comparison applies to the two projections. Comparing
lifts without the commutator requires agreement at *all* coordinates.
-/

open MulAction
noncomputable section
namespace TorsionCount

variable {ι G F : Type*} {q : ι → ℕ} [∀ i, NeZero (q i)]
  [Group G] [Field F] [MulSemiringAction G F]

def delta {n : ℕ} [NeZero n] (u : UnitsAt n) := (u.val - 1).val

lemma cast_delta {n : ℕ} [NeZero n] (u : UnitsAt n) :
    (delta u : ZMod n) = u.val - 1 := ZMod.natCast_zmod_val _

/-- The exponent offset avoids a subtraction in the natural numbers. -/
lemma offset {n : ℕ} [NeZero n] {z : F} (hz : IsPrimitiveRoot z n) (u : UnitsAt n) :
    z^u.val.val = z^(delta u) * z := by
  rw [← pow_succ]
  apply pow_eq_pow_of_modEq _ hz.pow_eq_one
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, Nat.cast_one,
    ZMod.natCast_zmod_val, cast_delta, sub_add_cancel]

variable {χ : G →* UnitsFamily q} {i : ι} {z : F}

def Acts (χ : G →* UnitsFamily q) (i : ι) (z : F) : Prop :=
  ∀ g : G, g • z = z^(χ g i).val.val

lemma Acts.fixes (ha : Acts χ i z) (hz : IsPrimitiveRoot z (q i)) :
    ∀ g ∈ χ.ker, g • z = z := by
  intro g hg
  rw [ha g, MonoidHom.mem_ker.mp hg, offset hz]
  change z^delta (1 : UnitsAt (q i)) * z = z
  simp [delta]

lemma Acts.right_lift (ha : Acts χ i z) (hz : IsPrimitiveRoot z (q i))
    {x y : F} (he : x = z*y) {g : G} (hg : g • y = y) :
    g • x = z^delta (χ g i) * x := by
  rw [he, smul_mul', hg, ha g, offset hz, mul_assoc]

variable [Fintype ι]

lemma Acts.cross_lifts (ha : Acts χ i z) (hz : IsPrimitiveRoot z (q i))
    {x y : F} (hx : x ≠ 0) (he : x = z*y) {a b : G}
    (hax : a • x = x) (hby : b • y = y) :
    (kerSize χ x : ZMod (q i)) * ((χ a i).val-1) * ((χ b i).val-1) = 0 := by
  let u := delta (χ a i)
  let v := delta (χ b i)
  have hb := ha.right_lift hz he hby
  have hcomm : (a*b) • x = z^(u*v) * ((b*a) • x) := by
    rw [mul_smul, mul_smul, hax, hb, smul_mul', hax, smul_pow', ha a, offset hz,
      mul_pow, ← pow_mul, mul_assoc]
  have hfix : ∀ g ∈ χ.ker, g • (z^(u*v)) = z^(u*v) := by
    intro g hg
    rw [smul_pow', ha.fixes hz g hg]
  have h := lift_power χ hx (pow_ne_zero _ (hz.ne_zero (NeZero.ne _))) hfix
      (by rw [map_mul, map_mul, mul_comm]) hcomm
  rw [← pow_mul, hz.pow_eq_one_iff_dvd, ← ZMod.natCast_eq_zero_iff,
    Nat.cast_mul, Nat.cast_mul, cast_delta, cast_delta] at h
  rw [mul_assoc, mul_comm]
  exact h

lemma Acts.same_lift (ha : Acts χ i z) (hz : IsPrimitiveRoot z (q i))
    {x y : F} (hx : x ≠ 0) (he : x = z*y) {a b : G}
    (hax : a • x = x) (hby : b • y = y) (hab : χ a = χ b) :
    Fixed (kerSize χ x) (χ b i) := by
  let v := delta (χ b i)
  have hb : b • x = z^v * (a • x) := by rw [hax]; exact ha.right_lift hz he hby
  have hfix : ∀ g ∈ χ.ker, g • (z^v) = z^v := by
    intro g hg
    rw [smul_pow', ha.fixes hz g hg]
  have h := lift_power χ hx (pow_ne_zero _ (hz.ne_zero (NeZero.ne _))) hfix hab.symm hb
  rw [← pow_mul, hz.pow_eq_one_iff_dvd, ← ZMod.natCast_eq_zero_iff,
    Nat.cast_mul, cast_delta, mul_comm] at h
  exact h

variable [DecidableEq ι]

def Charge (χ : G →* UnitsFamily q) (i : ι) (x : F) (w : ℕ) : Prop :=
  Allows (kerSize χ x) w (proj (imageStab χ x) i) (axis (imageStab χ x) i)

lemma full_or_split (hp : IsPrimePow (q i)) (ha : Acts χ i z)
    (hz : IsPrimitiveRoot z (q i)) {x y : F} {l : ℕ} (hx : x ≠ 0) (he : x^l = z*y^l) :
    Charge χ i x (q i).totient ∨ Charge χ i y (q i).totient ∨
      (imageStab χ x ≠ imageStab χ y ∧ ∃ w, 2 ≤ w ∧ (q i).totient = 2*w ∧
        Charge χ i x w ∧ Charge χ i y w) := by
  have hd := kerSize_pow_dvd χ x l
  have hd' : kerSize χ (x^l) ∣ kerSize χ y := by
    rw [he, kerSize_mul_fixed χ (hz.ne_zero (NeZero.ne _)) (ha.fixes hz)]
    exact kerSize_pow_dvd χ y l
  have hpow (g : G) (t : F) (h : g ∈ stabilizer G t) : g • t^l = t^l := by
    rw [smul_pow', mem_stabilizer_iff.mp h]
  have hcross : Cross (kerSize χ (x^l))
      (proj (imageStab χ x) i) (proj (imageStab χ y) i) := by
    rintro _ ⟨_, ⟨a, ha', rfl⟩, rfl⟩ _ ⟨_, ⟨b, hb', rfl⟩, rfl⟩
    exact ha.cross_lifts hz (pow_ne_zero _ hx) he (hpow a x ha') (hpow b y hb')
  have hboth : ∀ u ∈ axis (imageStab χ x) i, u ∈ axis (imageStab χ y) i →
      Fixed (kerSize χ (x^l)) u := by
    rintro u ⟨a,ha',heu⟩ ⟨b,hb',hev⟩
    have heq := ha.same_lift hz (pow_ne_zero _ hx) he (hpow a x ha') (hpow b y hb')
      (heu.trans hev.symm)
    rwa [hev, MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same] at heq
  rcases local_charge hp (axis_le_proj _ _) (axis_le_proj _ _) hcross hboth with
      h|h|⟨hne,w,hw,hw',ha',hb'⟩
  · exact Or.inl (h.of_dvd hd)
  · exact Or.inr (Or.inl (h.of_dvd hd'))
  exact Or.inr (Or.inr ⟨fun h ↦ hne (h ▸ rfl),w,hw,hw',ha'.of_dvd hd,hb'.of_dvd hd'⟩)

end TorsionCount
