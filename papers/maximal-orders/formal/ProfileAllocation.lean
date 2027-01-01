module

public import SeparatedProfile

@[expose] public section

/-!
# Whole and half allocations for a separated profile

A half allocation must cost at least two even when the field reduces the
size of the local unit group. The two incomparable supported stabilizers
force divisibility of the local profile by four.
-/

open Finset MulAction
noncomputable section
namespace TorsionCount

lemma split_size {n h m : ℕ} [NeZero n] (hp : IsPrimePow n)
    {A B R : Subgroup (UnitsAt n)} (ha : A ≤ R) (hb : B ≤ R)
    (hr : ∀ u ∈ R, u ^ n = 1)
    (he : ∀ u ∈ A, u ∈ B → Fixed h u)
    (hn : ¬∀ u ∈ A, Fixed h u) (hn' : ¬∀ u ∈ B, Fixed h u)
    (hm : Nat.card R ∣ m) (hv : m ∣ n.totient) :
    ∃ w, 2 ≤ w ∧ m = 2*w := by
  push Not at hn hn'
  obtain ⟨x,hx,hx'⟩ := hn
  obtain ⟨y,hy,hy'⟩ := hn'
  have hc : ¬IsCyclic (UnitsAt n) := by
    intro hc
    rcases cyclic_comparable hp (hr x (ha hx)) (hr y (hb hy)) with H|H
    · exact hx' (he _ hx (Subgroup.zpowers_le_of_mem hy H))
    exact hy' (he _ (Subgroup.zpowers_le_of_mem hx H) hy)
  have hA : 1 < Nat.card A := A.one_lt_card_iff_ne_bot.mpr fun heq ↦
    hx' (he x hx (bot_le (a := B) (heq ▸ hx)))
  have hR : Nat.card A < Nat.card R := Subgroup.card_lt_of_lt
    (lt_of_le_not_ge ha (fun hle ↦ hy' (he _ (hle (hb hy)) hy)))
  obtain ⟨p,k,hpr,hk,rfl⟩ := hp
  by_cases h2 : p = 2
  · subst p
    rw [Nat.totient_prime_pow Nat.prime_two hk, show 2-1 = 1 by rfl, mul_one] at hv
    obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hv
    have hj' := hR.trans_le (Nat.le_of_dvd (by positivity) hm)
    cases j with
    | zero => norm_num at hj'; omega
    | succ j =>
      rw [pow_succ] at hj' ⊢
      exact ⟨2^j, by omega, by omega⟩
  exact (hc (ZMod.isCyclic_units_of_prime_pow p (Nat.prime_iff.mpr hpr) h2 k)).elim

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {q : ι → ℕ}
  {W D E : Subgroup (UnitsFamily q)} {i : ι} {h : ℕ}

lemma allows_profile {w : ℕ} (hc : Allows h w (proj D i) (axis D i)) :
    max 1 w * profile D i ≤ (q i).totient * h.gcd (q i) := by
  rcases hc with he|⟨hp,he⟩
  · exact (Nat.mul_le_mul_left _ (Nat.le_of_dvd Nat.card_pos (profile_dvd_proj D i))).trans he
  rwa [profile_of_principal D i hp]

def Covered (i : ι) (D : Subgroup (UnitsFamily q)) (h c w : ℕ) : Prop :=
  w = 0 ∨ (2 ≤ w ∧ w * profile D i ≤ c * h.gcd (q i))

lemma Covered.of_dvd {c w b : ℕ} (hf : Covered i D h c w) (hd : h ∣ b)
    [NeZero (q i)] : Covered i D b c w := by
  rcases hf with rfl | ⟨hw, hw'⟩
  · exact Or.inl rfl
  exact Or.inr ⟨hw, hw'.trans (Nat.mul_le_mul_left _
    (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (NeZero.pos _))
      (Nat.gcd_dvd_gcd_of_dvd_left _ hd)))⟩

variable [∀ i, NeZero (q i)]

lemma covered_full {c : ℕ} (hc : 2 ≤ c)
    (ha : Allows h (q i).totient (proj D i) (axis D i)) :
    Covered i D h c c := by
  have he := allows_profile ha
  have hp := Nat.totient_pos.mpr (NeZero.pos (q i))
  rw [max_eq_right hp] at he
  exact Or.inr ⟨hc, Nat.mul_le_mul_left c (Nat.le_of_mul_le_mul_left he hp)⟩

omit [∀ i, NeZero (q i)] in
lemma covered_half {w c : ℕ} (hw : 2 ≤ w) (hc : 2 ≤ c) (he : (q i).totient = 2*w)
    (ha : Allows h w (proj D i) (axis D i)) :
    Covered i D h (2*c) c := by
  have hd := allows_profile ha
  rw [max_eq_right (show 1 ≤ w by omega), he, mul_comm 2 w, mul_assoc] at hd
  refine Or.inr ⟨hc, ?_⟩
  rw [mul_comm 2 c, mul_assoc]
  exact Nat.mul_le_mul_left c (Nat.le_of_mul_le_mul_left hd (by omega))

lemma profile_choice (hp : IsPrimePow (q i)) (hD : D ≤ W) (hE : E ≤ W)
    (hcross : Cross h (proj D i) (proj E i))
    (he : ∀ u ∈ axis D i, u ∈ axis E i → Fixed h u)
    (hc : 2 ≤ profile W i) :
    Covered i D h (profile W i) (profile W i) ∨
    Covered i E h (profile W i) (profile W i) ∨
      (D ≠ E ∧ ∃ w, profile W i = 2*w ∧
        Covered i D h (profile W i) w ∧ Covered i E h (profile W i) w) := by
  by_cases ha : Allows h (q i).totient (proj D i) (axis D i)
  · exact Or.inl (covered_full hc ha)
  by_cases hb : Allows h (q i).totient (proj E i) (axis E i)
  · exact Or.inr (Or.inl (covered_full hc hb))
  have hd := hcross.weak hp (fun hf ↦ hb (strong_charge hf))
  have hf := hcross.symm.weak hp (fun h' ↦ ha (strong_charge h'))
  have hA : axis D i ≤ supported W i :=
    fun u hu ↦ ⟨hD hu, hd u (axis_le_proj D i hu)⟩
  have hB : axis E i ≤ supported W i :=
    fun u hu ↦ ⟨hE hu, hf u (axis_le_proj E i hu)⟩
  have hv : Nat.card (supported W i) ∣ profile W i := dvd_mul_right ..
  obtain ⟨c,hc',he'⟩ := split_size hp hA hB (fun _ hu ↦ hu.2) he
    (fun h ↦ ha (weak_charge hd h)) (fun h ↦ hb (weak_charge hf h)) hv (profile_dvd W i)
  rcases local_charge hp (axis_le_proj D i) (axis_le_proj E i) hcross he with
    h|h|⟨hne,w,hw,eq,a,b⟩
  · contradiction
  · contradiction
  refine Or.inr (Or.inr ⟨fun e ↦ hne (e ▸ rfl), c, he', ?_⟩)
  rw [he']
  exact ⟨covered_half hw hc' eq a, covered_half hw hc' eq b⟩

end TorsionCount
