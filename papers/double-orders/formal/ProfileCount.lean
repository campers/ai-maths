module

public import ProfileAllocation

@[expose] public section

/-!
# A bound sensitive to the image of the joint multiplier action

We charge only factors of size greater than one. The products of the
stabilizer profiles cancel against the index in the point orbit formula.
-/

open Finset MulAction
noncomputable section
namespace TorsionCount

def expense (c : ℕ) := if 2 ≤ c then c else 0

variable {ι G F : Type*} [LinearOrder ι] [Fintype ι] {q : ι → ℕ}

lemma assign_cost {α : Type*} (c : ℕ) (T : Finset α) (C : α → ℕ → Prop)
    (hz : ∀ a, C a 0) {a b : α} (ha : a ∈ T) (hb : b ∈ T)
    (hc : C a c ∨ C b c ∨
      (a ≠ b ∧ ∃ w, c = 2*w ∧ C a w ∧ C b w)) :
    ∃ w : α → ℕ, ∑ t ∈ T, w t = c ∧ ∀ t, C t (w t) := by
  classical
  have one (a : α) (h : a ∈ T) (hf : C a c) :
      ∃ w : α → ℕ, ∑ t ∈ T, w t = c ∧ ∀ t, C t (w t) := by
    refine ⟨fun t ↦ if t = a then c else 0, by simp [h], ?_⟩
    intro t
    dsimp only
    split
    · subst t; exact hf
    exact hz t
  rcases hc with hf|hf|⟨hne,u,he,h1,h2⟩
  · exact one a ha hf
  · exact one b hb hf
  refine ⟨fun t ↦ (if t = a then u else 0) + (if t = b then u else 0), ?_, ?_⟩
  · rw [sum_add_distrib, he, two_mul]
    simp [ha,hb]
  intro t
  by_cases h : t = a
  · subst t; simpa [hne] using h1
  by_cases h' : t = b
  · subst t; simpa [h] using h2
  simpa [h,h'] using hz t

variable [Group G] [Field F] [MulSemiringAction G F] {χ : G →* UnitsFamily q}

lemma profile_orbit_price (hc : Pairwise fun i j ↦ (q i).Coprime (q j))
    (χ : G →* UnitsFamily q) {x : F} (ho : (orbit G x).Finite)
    (w : ι → ℕ) (hf : ∀ i, Covered i (imageStab χ x) (kerSize χ x)
      (profile χ.range i) (w i)) : ∑ i, w i ≤ (orbit G x).ncard := by
  have hD : imageStab χ x ≤ χ.range := Subgroup.map_le_range ..
  have hw : ∀ i, w i = 0 ∨ 2 ≤ w i := fun i ↦ (hf i).imp_right And.left
  have hprod : ∀ i, max 1 (w i) * profile (imageStab χ x) i ≤
      profile χ.range i * (kerSize χ x).gcd (q i) := by
    intro i
    rcases hf i with he | ⟨hn,he⟩
    · rw [he, max_eq_left (Nat.zero_le _), one_mul]
      refine (Nat.le_of_dvd (profile_pos ..) (profile_dvd_of_le hD i)).trans ?_
      exact Nat.le_mul_of_pos_right _ (Nat.gcd_pos_of_pos_left _ (kerSize_pos χ x ho))
    rwa [max_eq_right (show 1 ≤ w i by omega)]
  have h := prod_le_prod (s := univ) (fun i _ ↦ hprod i)
  rw [prod_mul_distrib, prod_mul_distrib, profile_prod _ hc, profile_prod _ hc] at h
  have he : (orbit G x).ncard * Nat.card (imageStab χ x) =
      Nat.card χ.range * kerSize χ x := by
    apply Nat.eq_of_mul_eq_mul_left (Subgroup.index_pos (H := χ.range))
    rw [← mul_assoc, ← orbit_count, mul_assoc, Subgroup.index_mul_card, ← mul_assoc,
      Subgroup.index_mul_card, mul_comm]
  apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α := imageStab χ x))
  rw [he]
  exact (Nat.mul_le_mul_right _ (price_le_product w hw univ)).trans
    (h.trans (Nat.mul_le_mul_left _ (Nat.le_of_dvd (kerSize_pos χ x ho)
      (gcd_prod_dvd hc _ univ))))

variable [∀ i, NeZero (q i)]

lemma profile_allocate {s : Finset F} {T : Finset (Tag q)}
    (ht : ∀ x ∈ s, tag χ x ∈ T) (i : ι) (hp : IsPrimePow (q i))
    (hw : Witness χ s i) :
    ∃ w : Tag q → ℕ, ∑ t ∈ T, w t = expense (profile χ.range i) ∧
      ∀ t, Covered i t.1 t.2 (profile χ.range i) (w t) := by
  unfold expense
  split
  case isFalse =>
    exact ⟨fun _ ↦ 0, by simp, fun _ ↦ Or.inl rfl⟩
  case isTrue hc =>
    obtain ⟨x,hx,y,hy,l,z,h0,he,hz,ha⟩ := hw
    apply assign_cost _ T (fun t ↦ Covered i t.1 t.2 (profile χ.range i))
      (fun _ ↦ Or.inl rfl) (ht _ hx) (ht _ hy)
    have hd := kerSize_pow_dvd χ x l
    have hd' : kerSize χ (x^l) ∣ kerSize χ y := by
      rw [he, kerSize_mul_fixed χ (hz.ne_zero (NeZero.ne _)) (ha.fixes hz)]
      exact kerSize_pow_dvd χ y l
    have hpow (g : G) (t : F) (h : g ∈ stabilizer G t) : g • t^l = t^l := by
      rw [smul_pow', mem_stabilizer_iff.mp h]
    have hcross : Cross (kerSize χ (x^l))
        (proj (imageStab χ x) i) (proj (imageStab χ y) i) := by
      rintro _ ⟨_, ⟨a, ha', rfl⟩, rfl⟩ _ ⟨_, ⟨b, hb', rfl⟩, rfl⟩
      exact ha.cross_lifts hz (pow_ne_zero _ h0) he (hpow a x ha') (hpow b y hb')
    have hboth : ∀ u ∈ axis (imageStab χ x) i, u ∈ axis (imageStab χ y) i →
        Fixed (kerSize χ (x^l)) u := by
      rintro u ⟨a,ha',heu⟩ ⟨b,hb',hev⟩
      have heq := ha.same_lift hz (pow_ne_zero _ h0) he (hpow a x ha') (hpow b y hb')
        (heu.trans hev.symm)
      rwa [hev, MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same] at heq
    rcases profile_choice hp (Subgroup.map_le_range ..) (Subgroup.map_le_range ..)
        hcross hboth hc with h|h|⟨hne,c,he',h₁,h₂⟩
    · exact Or.inl (h.of_dvd hd)
    · exact Or.inr (Or.inl (h.of_dvd hd'))
    exact Or.inr (Or.inr ⟨fun e ↦ hne (congrArg Prod.fst e),c,he',
      h₁.of_dvd hd,h₂.of_dvd hd'⟩)

omit [∀ i, NeZero (q i)] in
lemma sum_profile (χ : G →* UnitsFamily q) (s : Finset F)
    (hs : ∀ g : G, ∀ x ∈ s, g • x ∈ s)
    (hc : Pairwise fun i j ↦ (q i).Coprime (q j))
    (ha : ∀ T : Finset (Tag q), (∀ x ∈ s, tag χ x ∈ T) → ∀ i,
      ∃ w : Tag q → ℕ, ∑ t ∈ T, w t = expense (profile χ.range i) ∧
        ∀ t, Covered i t.1 t.2 (profile χ.range i) (w t)) :
    ∑ i, expense (profile χ.range i) ≤ s.card := by
  classical
  let T := s.image (tag χ)
  have ht : ∀ x ∈ s, tag χ x ∈ T := fun _ hx ↦ mem_image_of_mem _ hx
  choose w he hf using ha T ht
  have hcount : s.card = ∑ t ∈ T, #{x ∈ s | tag χ x = t} :=
    card_eq_sum_card_fiberwise (fun x hx ↦ ht x hx)
  simp_rw [← he]
  rw [sum_comm, hcount]
  apply sum_le_sum
  intro t ht'
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ht'
  have ho : (orbit G x).Finite := by
    apply (Finset.finite_toSet s).subset
    rintro _ ⟨g,rfl⟩
    exact hs g x hx
  refine (profile_orbit_price hc χ ho (fun i ↦ w i (tag χ x)) (fun i ↦ hf i _)).trans ?_
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_ (Finset.finite_toSet _)
  rintro _ ⟨g,rfl⟩
  rw [mem_coe, mem_filter]
  exact ⟨hs g x hx, by rw [tag, tag, imageStab_smul, kerSize_smul]⟩

theorem profile_count (χ : G →* UnitsFamily q) (s : Finset F)
    (hs : ∀ g : G, ∀ x ∈ s, g • x ∈ s)
    (hc : Pairwise fun i j ↦ (q i).Coprime (q j))
    (hp : ∀ i, IsPrimePow (q i)) (hw : ∀ i, Witness χ s i) :
    ∑ i, expense (profile χ.range i) ≤ s.card :=
  sum_profile χ s hs hc fun _ ht i ↦ profile_allocate ht i (hp i) (hw i)

/-- For ordinary matrix order a single root supplies each coordinate.
The corresponding part of its stabilizer image is trivial. -/
theorem single_count (χ : G →* UnitsFamily q) (s : Finset F)
    (hs : ∀ g : G, ∀ x ∈ s, g • x ∈ s)
    (hc : Pairwise fun i j ↦ (q i).Coprime (q j))
    (hw : ∀ i, ∃ x ∈ s, ∃ l : ℕ, IsPrimitiveRoot (x^l) (q i) ∧ Acts χ i (x^l)) :
    ∑ i, expense (profile χ.range i) ≤ s.card := by
  apply sum_profile χ s hs hc
  intro T ht i
  obtain ⟨x,hx,l,hz,ha⟩ := hw i
  apply assign_cost _ _ (fun t ↦ Covered i t.1 t.2 (profile χ.range i))
    (fun _ ↦ Or.inl rfl) (ht x hx) (ht x hx)
  left
  unfold expense
  split
  case isFalse => exact Or.inl rfl
  case isTrue he =>
    have hp : proj (imageStab χ x) i = ⊥ := by
      apply le_bot_iff.mp
      rintro _ ⟨_, ⟨g,hg,rfl⟩,rfl⟩
      change χ g i = 1
      have heq : (x^l)^(χ g i).val.val = (x^l)^(χ 1 i).val.val := by
        rw [← ha,← ha,one_smul,smul_pow',mem_stabilizer_iff.mp hg]
      have h := Units.ext (ZMod.val_injective _ (hz.pow_inj
        (ZMod.val_lt _) (ZMod.val_lt _) heq))
      rwa [map_one,Pi.one_apply] at h
    have hd := profile_dvd_proj (imageStab χ x) i
    rw [hp,Subgroup.card_bot] at hd
    refine Or.inr ⟨he, Nat.mul_le_mul_left _ ?_⟩
    change profile (imageStab χ x) i ≤ (kerSize χ x).gcd (q i)
    rw [Nat.eq_one_of_dvd_one hd]
    exact Nat.gcd_pos_of_pos_right _ (NeZero.pos _)

end TorsionCount
