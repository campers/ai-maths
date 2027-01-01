module

public import LiftRelations

@[expose] public section

/-!
# Summing over the set of roots

Group the points by the pair (image of the stabilizer, kernel orbit size).
Different orbits can have the same pair, which only helps the inequality.
-/

open Finset MulAction
noncomputable section
namespace TorsionCount

variable {ι G F : Type*} [DecidableEq ι] {q : ι → ℕ}

abbrev Tag (q : ι → ℕ) := Subgroup (UnitsFamily q) × ℕ

def Fits (i : ι) (t : Tag q) (w : ℕ) :=
  (w = 0 ∨ 2 ≤ w) ∧ Allows t.2 w (proj t.1 i) (axis t.1 i)

variable [∀ i, NeZero (q i)]

lemma fits_zero (i : ι) (t : Tag q) : Fits i t 0 :=
  ⟨Or.inl rfl, allows_zero ..⟩

lemma allocate (i : ι) {T : Finset (Tag q)} {a b : Tag q} (ha : a ∈ T) (hb : b ∈ T)
    (hc : Fits i a (q i).totient ∨ Fits i b (q i).totient ∨
     (a ≠ b ∧ ∃ w, (q i).totient = 2*w ∧ Fits i a w ∧ Fits i b w)) :
    ∃ w : Tag q → ℕ, ∑ t ∈ T, w t = (q i).totient ∧ ∀ t, Fits i t (w t) := by
  classical
  have single (c : Tag q) (h : c ∈ T) (hf : Fits i c (q i).totient) :
      ∃ w : Tag q → ℕ, ∑ t ∈ T, w t = (q i).totient ∧ ∀ t, Fits i t (w t) := by
    refine ⟨fun t ↦ if t = c then (q i).totient else 0, by simp [h], ?_⟩
    intro t
    dsimp only
    split
    · subst t; exact hf
    exact fits_zero ..
  rcases hc with h|h|⟨hne,w,he,h1,h2⟩
  · exact single _ ha h
  · exact single _ hb h
  refine ⟨fun t ↦ (if t = a then w else 0) + (if t = b then w else 0), ?_, ?_⟩
  · rw [sum_add_distrib, he, two_mul]
    simp [ha,hb]
  intro t
  by_cases h : t = a
  · subst t
    simpa [hne] using h1
  by_cases h' : t = b
  · subst t
    simpa [h] using h2
  simpa [h,h'] using fits_zero i t

variable [Fintype ι] [Group G] [Field F] [MulSemiringAction G F]
  {χ : G →* UnitsFamily q}

def tag (χ : G →* UnitsFamily q) (x : F) : Tag q := (imageStab χ x, kerSize χ x)

/-- One quotient of roots exhibits the prime power at this coordinate. -/
def Witness (χ : G →* UnitsFamily q) (s : Finset F) (i : ι) : Prop :=
  ∃ x ∈ s, ∃ y ∈ s, ∃ l : ℕ, ∃ z : F, x ≠ 0 ∧ x^l = z*y^l ∧
    IsPrimitiveRoot z (q i) ∧ Acts χ i z

lemma allocate_of_witness {s : Finset F} {T : Finset (Tag q)}
    (ht : ∀ x ∈ s, tag χ x ∈ T) (i : ι) (hp : IsPrimePow (q i)) (hq : 2 < q i)
    (hw : Witness χ s i) :
    ∃ w : Tag q → ℕ, ∑ t ∈ T, w t = (q i).totient ∧ ∀ t, Fits i t (w t) := by
  obtain ⟨x,hx,y,hy,l,z,h0,he,hz,ha⟩ := hw
  apply allocate i (ht _ hx) (ht _ hy)
  have h2 : 2 ≤ (q i).totient := by
    obtain ⟨k,hk⟩ := Nat.totient_even hq
    have := Nat.totient_pos.mpr (NeZero.pos (q i))
    omega
  rcases full_or_split hp ha hz h0 he with h|h|⟨hne,w,hw',he',h1,h2'⟩
  · exact Or.inl ⟨Or.inr h2,h⟩
  · exact Or.inr (Or.inl ⟨Or.inr h2,h⟩)
  exact Or.inr (Or.inr ⟨fun h ↦ hne (congrArg Prod.fst h), w, he', ⟨Or.inr hw',h1⟩,
    ⟨Or.inr hw',h2'⟩⟩)

theorem stabilizer_count (χ : G →* UnitsFamily q) (s : Finset F)
    (hs : ∀ g : G, ∀ x ∈ s, g • x ∈ s)
    (hc : Pairwise fun i j ↦ (q i).Coprime (q j))
    (hp : ∀ i, IsPrimePow (q i)) (hq : ∀ i, 2 < q i)
    (hw : ∀ i, Witness χ s i) :
    ∑ i, (q i).totient ≤ χ.range.index * s.card := by
  classical
  let T := s.image (tag χ)
  have ht : ∀ x ∈ s, tag χ x ∈ T := fun _ hx ↦ mem_image_of_mem _ hx
  choose w he hf using fun i ↦ allocate_of_witness ht i (hp i) (hq i) (hw i)
  have hcount : s.card = ∑ t ∈ T, #{x ∈ s | tag χ x = t} :=
    card_eq_sum_card_fiberwise (fun x hx ↦ ht x hx)
  simp_rw [← he]
  rw [sum_comm, hcount, mul_sum]
  apply sum_le_sum
  intro t ht'
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ht'
  have ho : (orbit G x).Finite := by
    apply (Finset.finite_toSet s).subset
    rintro _ ⟨g,rfl⟩
    exact hs g x hx
  refine (orbit_price hc (kerSize_pos χ x ho) (fun i ↦ w i (tag χ x)) (imageStab χ x)
      (fun i ↦ (hf i _).1) (fun i ↦ (hf i _).2)).trans ?_
  rw [orbit_count, ← Set.ncard_coe_finset]
  apply Nat.mul_le_mul_left
  refine Set.ncard_le_ncard ?_ (Finset.finite_toSet _)
  rintro _ ⟨g,rfl⟩
  rw [mem_coe, mem_filter]
  exact ⟨hs g x hx, by rw [tag, tag, imageStab_smul, kerSize_smul]⟩

end TorsionCount
