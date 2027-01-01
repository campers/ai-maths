module

public import PowerMatch

@[expose] public section

/-!
# Recovery from arbitrary exponent sets

We may have more than n+1 observations. A single subset of n+1 exponents
need not have gcd one. Keep the least exponent in every comparison, so that
its distinct powers align all the matches before taking the gcd.
-/

namespace PowerSum

variable {ι K F : Type} [Fintype ι] [Nonempty ι] [Field K] [CharZero K] [IsAlgClosed K]
  [Field F] [CharZero F] [Algebra K F] [IsAlgClosed F]

private theorem select_shifts (A : Finset ℕ) (hcard : Fintype.card ι < A.card)
    (a l : ℕ) (ha : a ∈ A) (hmin : ∀ t ∈ A, a ≤ t) (hl : l ∈ A) :
    ∃ b : ι → ℕ, Function.Injective b ∧ (∀ i, 0 < b i) ∧ (∀ i, a + b i ∈ A) ∧
      (l = a ∨ l ∈ Set.range (fun i => a + b i)) := by
  have hsub := Finset.erase_subset_erase a (Finset.singleton_subset_iff.mpr hl)
  have hlo : (({l} : Finset ℕ).erase a).card ≤ Fintype.card ι := by
    apply (Finset.card_le_card (Finset.erase_subset _ _)).trans
    rw [Finset.card_singleton]
    exact Fintype.card_pos
  have hhi : Fintype.card ι ≤ (A.erase a).card := by
    rw [Finset.card_erase_of_mem ha]
    omega
  obtain ⟨T, hT, ht, hTc⟩ := Finset.exists_subsuperset_card_eq hsub hlo hhi
  let e : ι ≃ ↥T := Fintype.equivOfCardEq (by rw [Fintype.card_coe, hTc])
  have hm (i : ι) := Finset.mem_erase.mp (ht (e i).property)
  have hlt (i : ι) : a < (e i).val := lt_of_le_of_ne (hmin _ (hm i).2) (hm i).1.symm
  let b : ι → ℕ := fun i => (e i).val - a
  have hsum (i : ι) : a + b i = (e i).val := Nat.add_sub_of_le (hlt i).le
  refine ⟨b, ?_, fun i => Nat.sub_pos_of_lt (hlt i), ?_, ?_⟩
  · intro i j hij
    apply e.injective
    apply Subtype.ext
    rw [← hsum, ← hsum j, hij]
  · intro i
    rw [hsum]
    exact (hm i).2
  · by_cases hel : l = a
    · exact Or.inl hel
    · have hlT := hT (Finset.mem_erase.mpr ⟨hel, Finset.mem_singleton_self l⟩)
      refine Or.inr ⟨e.symm ⟨l, hlT⟩, ?_⟩
      change a + b _ = l
      rw [hsum, e.apply_symm_apply]

theorem generic_match (A : Finset ℕ) (hp : ∀ k ∈ A, 0 < k)
    (hcard : Fintype.card ι < A.card) (hgcd : A.gcd id = 1)
    (w : ι → K) (hw : ∀ i, w i ≠ 0) (hs : Separated w)
    (x y : ι → F) (hx : AlgebraicIndependent K x)
    (he : ∀ k ∈ A, (∑ i, algebraMap K F (w i) * x i ^ k) =
      ∑ i, algebraMap K F (w i) * y i ^ k) :
    ∀ i, ∃ j, w i = w j ∧ x i = y j := by
  classical
  have hA := Finset.card_pos.mp (lt_trans Fintype.card_pos hcard)
  let a := A.min' hA
  have ha : a ∈ A := Finset.min'_mem A hA
  have get (l : ℕ) (hl : l ∈ A) (i : ι) :
      ∃ j, w i = w j ∧ x i ^ a = y j ^ a ∧ x i ^ l = y j ^ l := by
    obtain ⟨b, hb, hbpos, hba, hbl⟩ :=
      select_shifts A hcard a l ha (Finset.min'_le A) hl
    have he' (k : ℕ) (hk : k = a ∨ k ∈ Set.range (fun j => a + b j)) :
        (∑ j, algebraMap K F (w j) * x j ^ k) =
        ∑ j, algebraMap K F (w j) * y j ^ k := by
      apply he
      rcases hk with rfl | ⟨j, rfl⟩
      · exact ha
      · exact hba j
    obtain ⟨j, hwj, hj⟩ :=
      match_powers a (hp a ha) b hb hbpos w hw hs x y hx he' i
    exact ⟨j, hwj, hj a (Or.inl rfl), hj l hbl⟩
  choose f hf using get a ha
  have hxi := power_injective hx a (hp a ha)
  have hfi : Function.Injective f := by
    intro i j hij
    exact hxi ((hf i).2.1.trans (hij ▸ (hf j).2.1.symm))
  intro i
  refine ⟨f i, (hf i).1, ?_⟩
  have hdiv : orderOf (y (f i) / x i) ∣ A.gcd id := by
    apply Finset.dvd_gcd
    intro l hl
    obtain ⟨j, _, hja, hjl⟩ := get l hl i
    obtain ⟨k, rfl⟩ := (Finite.injective_iff_bijective.mp hfi).2 j
    have hki : k = i := hxi ((hf k).2.1.trans hja.symm)
    subst k
    apply orderOf_dvd_iff_pow_eq_one.mpr
    rw [id, div_pow, ← hjl, div_self (pow_ne_zero _ (hx.ne_zero i))]
  rw [hgcd] at hdiv
  exact ((div_eq_one_iff_eq (hx.ne_zero i)).mp
    (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hdiv))).symm

end PowerSum
