module

public import Dyadic

@[expose] public section

noncomputable section
namespace TorsionCount

variable {q h : ℕ}

/-- A charge of zero has multiplicative factor one. -/
def Allows (h w : ℕ) (P A : Subgroup (UnitsAt q)) : Prop :=
  max 1 w * Nat.card P ≤ q.totient * h.gcd q ∨
    (∀ u ∈ P, u^q = 1) ∧ max 1 w * Nat.card A ≤ q.totient * h.gcd q

lemma allows_zero [NeZero q] (h : ℕ) (P A : Subgroup (UnitsAt q)) : Allows h 0 P A := by
  left
  have hle := P.card_le_card_group
  rw [Nat.card_eq_fintype_card (α := UnitsAt q), ZMod.card_units_eq_totient] at hle
  simp only [max_eq_left (Nat.zero_le 1), one_mul]
  exact hle.trans (Nat.le_mul_of_pos_right _ (Nat.gcd_pos_of_pos_right _ (NeZero.pos q)))

lemma Allows.of_dvd [NeZero q] {P A : Subgroup (UnitsAt q)} {w k : ℕ}
    (hc : Allows h w P A) (hd : h ∣ k) : Allows k w P A := by
  have hm := Nat.mul_le_mul_left q.totient (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right k (NeZero.pos q))
    (Nat.gcd_dvd_gcd_of_dvd_left q hd))
  rcases hc with h1|⟨h1,h2⟩
  · exact Or.inl (h1.trans hm)
  exact Or.inr ⟨h1,h2.trans hm⟩

lemma strong_charge [NeZero q] {P A : Subgroup (UnitsAt q)}
    (hf : ∀ u ∈ P, Fixed h u) : Allows h q.totient P A := by
  left
  rw [max_eq_right (Nat.totient_pos.mpr (NeZero.pos q))]
  exact Nat.mul_le_mul_left _ (fits_of_fixed hf)

lemma Cross.weak (hq : IsPrimePow q) {P Q : Subgroup (UnitsAt q)}
    (hp : Cross h P Q) (hn : ¬∀ u ∈ Q, Fixed h u) : ∀ u ∈ P, u^q = 1 := by
  push Not at hn
  obtain ⟨v,hv,hn⟩ := hn
  intro u hu
  apply principal_pow hq
  intro he
  apply hn
  exact he.mul_right_cancel ((hp.symm _ hv _ hu).trans (zero_mul _).symm)

lemma weak_charge [NeZero q] {P A : Subgroup (UnitsAt q)}
    (hw : ∀ u ∈ P, u^q = 1) (hf : ∀ u ∈ A, Fixed h u) :
    Allows h q.totient P A := by
  right
  refine ⟨hw, ?_⟩
  rw [max_eq_right (Nat.totient_pos.mpr (NeZero.pos q))]
  exact Nat.mul_le_mul_left _ (fits_of_fixed hf)

lemma half_charge {P A : Subgroup (UnitsAt q)} {w : ℕ} (hw : ∀ u ∈ P, u^q = 1)
    (hc : Nat.card A ≤ 2 * Nat.gcd h q) (he : q.totient = 2*w) (hw' : 2 ≤ w) :
    Allows h w P A := by
  right
  refine ⟨hw, ?_⟩
  rw [max_eq_right (by omega : 1 ≤ w), he, mul_comm 2 w, mul_assoc]
  exact Nat.mul_le_mul_left _ hc

/-- A full assignment or a pair of half assignments. The two supported
subgroups in a split are different, hence come from different root orbits. -/
theorem local_charge (hq : IsPrimePow q) {P Q A B : Subgroup (UnitsAt q)}
    (hA : A ≤ P) (hB : B ≤ Q)
    (hp : Cross h P Q) (he : ∀ u ∈ A, u ∈ B → Fixed h u) :
    Allows h q.totient P A ∨ Allows h q.totient Q B ∨
      (A ≠ B ∧ ∃ w, 2 ≤ w ∧ q.totient = 2*w ∧ Allows h w P A ∧ Allows h w Q B) := by
  let : NeZero q := ⟨hq.ne_zero⟩
  by_cases h1 : ∀ u ∈ P, Fixed h u
  · exact Or.inl (strong_charge h1)
  by_cases h2 : ∀ u ∈ Q, Fixed h u
  · exact Or.inr (Or.inl (strong_charge h2))
  have ha := hp.weak hq h2
  have hb := hp.symm.weak hq h1
  by_cases h3 : ∀ u ∈ A, Fixed h u
  · exact Or.inl (weak_charge ha h3)
  by_cases h4 : ∀ u ∈ B, Fixed h u
  · exact Or.inr (Or.inl (weak_charge hb h4))
  have ha' : ∀ u ∈ A, u^q = 1 := fun u hu ↦ ha _ (hA hu)
  have hb' : ∀ u ∈ B, u^q = 1 := fun u hu ↦ hb _ (hB hu)
  have hn : ¬IsCyclic (UnitsAt q) := by
    intro hc
    push Not at h3 h4
    obtain ⟨x, hx, hnx⟩ := h3
    obtain ⟨y, hy, hny⟩ := h4
    rcases cyclic_comparable hq (ha' x hx) (hb' y hy) with H|H
    · exact hnx (he _ hx (Subgroup.zpowers_le_of_mem hy H))
    exact hny (he _ (Subgroup.zpowers_le_of_mem hx H) hy)
  right
  right
  refine ⟨fun hAB ↦ h3 (fun u hu ↦ he u hu (hAB ▸ hu)), ?_⟩
  have hc : Cross h A B := fun x hx y hy ↦ hp _ (hA hx) _ (hB hy)
  obtain ⟨p,k,hpr,hk,heq⟩ := hq
  subst q
  by_cases h2' : p = 2
  · subst p
    have hk3 : 3 ≤ k := by
      by_contra! he'
      exact hn ((ZMod.isCyclic_units_two_pow_iff k).mpr (by omega))
    have hd : 4 ∣ 2^k := pow_dvd_pow 2 (by omega : 2 ≤ k)
    have he' : (2^k).totient = 2 * 2^(k-2) := by
      rw [Nat.totient_prime_pow Nat.prime_two hk, show k-1 = k-2+1 by omega, pow_succ]
      simp [mul_comm]
    have hw : 2 ≤ 2^(k-2) := by
      exact le_self_pow₀ (by omega : 1 ≤ 2) (by omega)
    exact ⟨_, hw, he',
      half_charge ha (dyadic_half (by omega) hd hc he ha' hb' h4) he' hw,
      half_charge hb (dyadic_half (by omega) hd hc.symm (fun u hu hv ↦ he u hv hu) hb' ha' h3)
        he' hw⟩
  exact (hn (ZMod.isCyclic_units_of_prime_pow p (Nat.prime_iff.mpr hpr) h2' k)).elim

end TorsionCount
