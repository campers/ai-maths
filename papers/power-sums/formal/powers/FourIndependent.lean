module

public import FourTrinomial
public import FourQuartic
public import FourSplit

@[expose] public section

/-! Zero triples with two independent coordinates. -/

namespace PowerSum

variable {K F : Type} [Field K] [CharZero K] [IsAlgClosed K]
    [Field F] [CharZero F] [Algebra K F] [IsAlgClosed F]

private theorem shifted_gcd (a b c : ℕ) (hab : a < b) (hbc : b < c)
    (h : Nat.gcd a (Nat.gcd b c) = 1) :
    Nat.gcd a (Nat.gcd (b-a) (c-a)) = 1 := by
  let d := Nat.gcd a (Nat.gcd (b-a) (c-a))
  have hda : d ∣ a := Nat.gcd_dvd_left _ _
  have hds : d ∣ Nat.gcd (b-a) (c-a) := Nat.gcd_dvd_right _ _
  have hdb : d ∣ b := by
    simpa only [Nat.add_sub_of_le hab.le] using
      dvd_add hda (hds.trans (Nat.gcd_dvd_left _ _))
  have hdc : d ∣ c := by
    simpa only [Nat.add_sub_of_le (hab.trans hbc).le] using
      dvd_add hda (hds.trans (Nat.gcd_dvd_right _ _))
  exact Nat.eq_one_of_dvd_one (h ▸ Nat.dvd_gcd hda (Nat.dvd_gcd hdb hdc) : d ∣ 1)

private theorem shift_even (a b c : ℕ) (hab : a < b) (hbc : b < c)
    (hg : Nat.gcd a (Nat.gcd (b-a) (c-a)) = 1)
    (he : Nat.gcd (b-a) (c-a) % 2 = 0) : Odd a ∧ Odd b ∧ Odd c := by
  have hd : 2 ∣ Nat.gcd (b-a) (c-a) := Nat.dvd_of_mod_eq_zero he
  have hoa : Odd a := by
    apply Nat.not_even_iff_odd.mp
    intro hae
    have h2 := Nat.dvd_gcd (even_iff_two_dvd.mp hae) hd
    rw [hg] at h2
    omega
  have heab := even_iff_two_dvd.mpr (hd.trans (Nat.gcd_dvd_left _ _))
  have heac := even_iff_two_dvd.mpr (hd.trans (Nat.gcd_dvd_right _ _))
  exact ⟨hoa, (Nat.add_sub_of_le hab.le) ▸ hoa.add_even heab,
    (Nat.add_sub_of_le (hab.trans hbc).le) ▸ hoa.add_even heac⟩

/-- In a common zero over a field extension, an independent first pair
forces one of the two normalized exceptions. -/
theorem four_independent (a b c : ℕ) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hg : Nat.gcd a (Nat.gcd b c) = 1)
    (x y : Fin 2 → F) (hx : AlgebraicIndependent K x)
    (he : ∀ l : ℕ, l = a ∨ l = b ∨ l = c →
      (∑ i, x i ^ l) + (∑ i, y i ^ l) = 0) :
    (Odd a ∧ Odd b ∧ Odd c) ∨ (a = 1 ∧ b = 2 ∧ c = 5) := by
  let s : Fin 2 → ℕ := ![b-a, c-a]
  have hs : Function.Injective s := StrictMono.injective
    (Fin.strictMono_iff_lt_succ.mpr fun i => by
      fin_cases i
      change b-a < c-a
      omega)
  have hp (i : Fin 2) : 0 < s i := by
    fin_cases i
    · exact Nat.sub_pos_of_lt hab
    · exact Nat.sub_pos_of_lt (hab.trans hbc)
  refine pair_shrink_to_basis a ha s hs hp (fun _ => (1 : K)) (fun _ => one_ne_zero)
    (fun _ => -1) (fun _ => neg_ne_zero.mpr one_ne_zero) _ ?_ x y hx ?_
  · intro L _ _ _ _ X Y hX heq
    have hsg := shifted_gcd a b c hab hbc hg
    have hsi (l : ℕ) (hl : l = a ∨ l = a+(b-a) ∨ l = a+(c-a)) :
        (∑ i, X i ^ l) + (∑ i, Y i ^ l) = 0 := by
      have hr : l = a ∨ l ∈ Set.range (fun i => a + s i) := by
        rcases hl with h | h | h
        · exact .inl h
        · exact .inr ⟨0, h.symm⟩
        · exact .inr ⟨1, h.symm⟩
      have h := heq l hr
      simp only [map_one, map_neg, one_mul, neg_mul, Finset.sum_neg_distrib] at h
      rw [h, neg_add_cancel]
    rcases four_trinomial a (b-a) (c-a) ha (by omega) (by omega) hsg X Y hX hsi with
      heven | ⟨hg1,u,v,z,huv,hz,hr,hsum,ht⟩
    · exact .inl (shift_even a b c hab hbc hsg heven)
    · obtain ⟨hc4,hpoly⟩ := sparse_split (b-a) (c-a) (by omega) (by omega) u v huv z hz hr
      have hb13 : b-a = 1 ∨ b-a = 3 := by
        rw [hc4] at hg1
        by_cases h : b-a = 2
        · rw [h] at hg1
          contradiction
        · omega
      have h := quartic_pair a (b-a) ha hb13 u v huv z hpoly hsum ht
      right
      omega
  · intro l hl
    simp only [map_one, map_neg, one_mul, neg_mul, Finset.sum_neg_distrib]
    apply eq_neg_of_add_eq_zero_left
    apply he
    rcases hl with h | ⟨i,rfl⟩
    · exact .inl h
    · fin_cases i
      · exact .inr (.inl (Nat.add_sub_of_le hab.le))
      · exact .inr (.inr (Nat.add_sub_of_le (hab.trans hbc).le))

end PowerSum
