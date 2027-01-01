module

public import FourCoprime
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.RingTheory.Localization.Ideal

@[expose] public section

noncomputable section
namespace PowerSum
open MvPolynomial
local notation "R" => MvPolynomial (Fin 4) ℂ

/-- Raising roots of unity to a coprime positive power extends to an automorphism of
their cyclotomic field. It also fixes zero. -/
private theorem phase_scalar_pow (q m : ℕ) (hq : 0 < q) (hm : 0 < m) (hc : m.Coprime q) (z : Fin 4 → ℂ)
    (hz : ∀ i, z i = 0 ∨ z i ^ q = 1) :
    (∑ i, z i ^ m = 0) ↔ ∑ i, z i = 0 := by
  have : NeZero q := ⟨hq.ne'⟩
  let ζ := Complex.exp (2 * Real.pi * Complex.I / q)
  have hζ : IsPrimitiveRoot ζ q := Complex.isPrimitiveRoot_exp q hq.ne'
  let E := IntermediateField.adjoin ℚ {ζ}
  have : IsCyclotomicExtension {q} ℚ E := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  let μ := IsCyclotomicExtension.zeta q ℚ E
  have hμ : IsPrimitiveRoot μ q := IsCyclotomicExtension.zeta_spec q ℚ E
  have hμm := hμ.pow_of_coprime m hc
  have hi := Polynomial.cyclotomic.irreducible_rat hq
  have hp : minpoly ℚ (hμ.powerBasis ℚ).gen = minpoly ℚ (hμm.powerBasis ℚ).gen := by
    rw [hμ.powerBasis_gen ℚ, hμm.powerBasis_gen ℚ,
      ← hμ.minpoly_eq_cyclotomic_of_irreducible hi, hμm.minpoly_eq_cyclotomic_of_irreducible hi]
  let σ := (hμ.powerBasis ℚ).equivOfMinpoly (hμm.powerBasis ℚ) hp
  have hσ : σ μ = μ ^ m := by
    simpa only [hμ.powerBasis_gen ℚ, hμm.powerBasis_gen ℚ] using
      (hμ.powerBasis ℚ).equivOfMinpoly_gen (hμm.powerBasis ℚ) hp
  have he : ∀ i, ∃ x : E, E.val.toRingHom x = z i ∧ σ x = x ^ m := by
    intro i
    rcases hz i with hi | hi
    · exact ⟨0, by simp [hi, zero_pow hm.ne']⟩
    obtain ⟨n, -, hn⟩ := (hμ.map_of_injective E.val.toRingHom.injective).eq_pow_of_pow_eq_one hi
    exact ⟨μ ^ n, (map_pow E.val.toRingHom _ _).trans hn, by rw [map_pow, hσ, pow_right_comm]⟩
  choose x hx hσx using he
  have hs : E.val.toRingHom (σ (∑ i, x i)) = ∑ i, z i ^ m := by
    simp only [map_sum, hσx, map_pow, hx]
  have hs' : E.val.toRingHom (∑ i, x i) = ∑ i, z i := by
    simp only [map_sum, hx]
  rw [← hs, ← hs', ← map_zero E.val.toRingHom]
  rw [E.val.toRingHom.injective.eq_iff, E.val.toRingHom.injective.eq_iff]
  nth_rw 1 [← map_zero σ]
  exact σ.injective.eq_iff

private theorem phase_scalar (q : ℕ) (hq : Odd q) (z : Fin 4 → ℂ)
    (hz : ∀ i, z i = 0 ∨ z i ^ q = 1) :
    (∑ i, z i ^ 2 = 0) ↔ ∑ i, z i = 0 :=
  phase_scalar_pow q 2 hq.pos (by decide) hq.coprime_two_left z hz

variable {A : Type} [CommRing A]

/-- A product of pairwise coprime factors admits separate tests modulo
each factor, even when the ambient ideal is not radical. -/
private theorem phase_split (J : Ideal A) (g : ℂ → A) (s : Finset ℂ) (v : A)
    (hc : ∀ a b, a ≠ b → IsCoprime (g a) (g b))
    (hp : (∏ a ∈ s, g a) ∈ J)
    (hv : ∀ a ∈ s, v ∈ Ideal.span {g a} ⊔ J) : v ∈ J := by
  induction s using Finset.induction_on generalizing J with
  | empty =>
    rw [Finset.prod_empty] at hp
    rw [(Ideal.eq_top_iff_one J).mpr hp]
    trivial
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at hp
    let P := ∏ b ∈ s, g b
    have hP : v ∈ Ideal.span {P} ⊔ J := by
      apply ih (Ideal.span {P} ⊔ J) (Ideal.mem_sup_left (Ideal.mem_span_singleton_self P))
      intro b hb
      exact (show Ideal.span {g b} ⊔ J ≤ Ideal.span {g b} ⊔ (Ideal.span {P} ⊔ J) from
        sup_le_sup le_rfl le_sup_right) (hv b (Finset.mem_insert_of_mem hb))
    obtain ⟨u, b, hb, hbu⟩ := Ideal.mem_span_singleton_sup.mp hP
    obtain ⟨w, c, hc', hcw⟩ :=
      Ideal.mem_span_singleton_sup.mp (hv a (Finset.mem_insert_self a s))
    have h₁ : g a * v ∈ J := by
      rw [← hbu, mul_add, mul_left_comm]
      exact J.add_mem (J.mul_mem_left _ hp) (J.mul_mem_left _ hb)
    have h₂ : P * v ∈ J := by
      rw [← hcw, mul_add, mul_left_comm, mul_comm P (g a)]
      exact J.add_mem (J.mul_mem_left _ hp) (J.mul_mem_left _ hc')
    obtain ⟨r, d, hd⟩ : IsCoprime (g a) P :=
      IsCoprime.prod_right fun z hz => hc a z (fun h => ha (h.symm ▸ hz))
    rw [← one_mul v, ← hd, add_mul, mul_assoc, mul_assoc]
    exact J.add_mem (J.mul_mem_left _ h₁) (J.mul_mem_left _ h₂)

private theorem phase_assigned (q m : ℕ)
    (hscalar : ∀ z : Fin 4 → ℂ, (∀ i, z i = 0 ∨ z i ^ q = 1) →
      (∑ i, z i ^ 2 = 0) → ∑ i, z i ^ m = 0) (J : Ideal A)
    (f : ℂ →+* A) (t : A) (ht : IsUnit t) (x : Fin 4 → A)
    (h2 : (∑ i, x i ^ 2) ∈ J) (z : Fin 4 → ℂ)
    (hz : ∀ i, z i = 0 ∨ z i ^ q = 1)
    (hx : ∀ i, x i - f (z i) * t ∈ J) : (∑ i, x i ^ m) ∈ J := by
  by_cases hJ : J = ⊤
  · rw [hJ]
    trivial
  have : Nontrivial (A ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJ
  let π := Ideal.Quotient.mk J
  let g := π.comp f
  have hπ : ∀ i, π (x i) = g (z i) * π t := by
    intro i
    exact (Ideal.Quotient.eq.mpr (hx i)).trans (map_mul π _ _)
  have h : (∑ i, z i ^ 2) = 0 := by
    apply g.injective
    rw [map_zero]
    apply (ht.map π |>.pow 2).mul_left_inj.mp
    have h' : π (∑ i, x i ^ 2) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h2
    simpa only [map_sum, map_pow, hπ, mul_pow, Finset.sum_mul, zero_mul] using h'
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change π (∑ i, x i ^ m) = 0
  rw [map_sum]
  simp only [map_pow, hπ, mul_pow, ← Finset.sum_mul]
  simp only [← map_pow, ← map_sum, hscalar z hz h, map_zero, zero_mul]

private theorem phase_all (q m : ℕ)
    (hscalar : ∀ z : Fin 4 → ℂ, (∀ i, z i = 0 ∨ z i ^ q = 1) →
      (∑ i, z i ^ 2 = 0) → ∑ i, z i ^ m = 0) (J : Ideal A)
    (f : ℂ →+* A) (t : A) (ht : IsUnit t) (x : Fin 4 → A)
    (h2 : (∑ i, x i ^ 2) ∈ J)
    (s : Finset ℂ) (hs : ∀ a ∈ s, a = 0 ∨ a ^ q = 1)
    (hp : ∀ i, (∏ a ∈ s, (x i - f a * t)) ∈ J)
    (u : Finset (Fin 4))
    (hx : ∀ i ∉ u, ∃ a ∈ s, x i - f a * t ∈ J) : (∑ i, x i ^ m) ∈ J := by
  induction u using Finset.induction_on generalizing J with
  | empty =>
    choose z hz he using (fun i => hx i (Finset.notMem_empty i))
    exact phase_assigned q m hscalar J f t ht x h2 z (fun i => hs _ (hz i)) he
  | @insert i u hi ih =>
    refine phase_split J (fun a => x i - f a * t) s _ ?_ (hp i) ?_
    · intro a b hab
      have h : IsUnit ((x i - f a * t) - (x i - f b * t)) := by
        rw [sub_sub_sub_cancel_left, ← sub_mul, ← map_sub]
        exact ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab.symm)).map f).mul ht
      refine ⟨↑h.unit⁻¹, -↑h.unit⁻¹, ?_⟩
      rw [neg_mul, ← sub_eq_add_neg, ← mul_sub]
      exact (congrArg (fun u : A => ↑h.unit⁻¹ * u) h.unit_spec.symm).trans (Units.inv_mul _)
    · intro a ha
      apply ih (Ideal.span {x i - f a * t} ⊔ J) (Ideal.mem_sup_right h2)
        (fun j => Ideal.mem_sup_right (hp j))
      intro j hj
      by_cases he : j = i
      · subst j
        exact ⟨a, ha, Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)⟩
      obtain ⟨b, hb, hm⟩ := hx j (by simp [he, hj])
      exact ⟨b, hb, Ideal.mem_sup_right hm⟩

private theorem phase_transfer (q m : ℕ) (hq : 0 < q)
    (hscalar : ∀ z : Fin 4 → ℂ, (∀ i, z i = 0 ∨ z i ^ q = 1) →
      (∑ i, z i ^ 2 = 0) → ∑ i, z i ^ m = 0)
    (L : Ideal R) (h2 : ps 2 ∈ L)
    (hm : ∀ i j : Fin 4, X i * X j * (X j ^ q - X i ^ q) ∈ L)
    (k : Fin 4) : ∃ n : ℕ, X k ^ n * ps m ∈ L := by
  have : NeZero q := ⟨hq.ne'⟩
  let S := Localization.Away (X k : R)
  let φ := algebraMap R S
  let J := L.map φ
  let t := φ (X k)
  have ht : IsUnit t := IsLocalization.Away.algebraMap_isUnit (X k)
  let f := φ.comp C
  let x := fun i : Fin 4 => φ (X i)
  let s := Polynomial.nthRootsFinset q (1 : ℂ)
  have hs : ∀ a ∈ s, a ^ q = 1 := fun _ ha =>
    (Polynomial.mem_nthRootsFinset hq 1).mp ha
  have hp : ∀ i, (∏ a ∈ insert 0 s, (x i - f a * t)) ∈ J := by
    intro i
    have h0 : 0 ∉ s := fun h => zero_ne_one ((zero_pow hq.ne').symm.trans (hs 0 h))
    rw [Finset.prod_insert h0, map_zero, zero_mul, sub_zero]
    have hζ := (Complex.isPrimitiveRoot_exp q hq.ne').map_of_injective
      (C_injective (Fin 4) ℂ)
    have hfac : (X i : R) ^ q - X k ^ q = ∏ a ∈ s, (X i - C a * X k) := by
      rw [hζ.pow_sub_pow_eq_prod_sub_mul _ _ hq]
      have he : Polynomial.nthRootsFinset q (1 : R) = s.image C := by
        ext y
        rw [Polynomial.mem_nthRootsFinset hq, Finset.mem_image]
        constructor
        · intro hy
          obtain ⟨n, -, hn⟩ := hζ.eq_pow_of_pow_eq_one hy
          refine ⟨Complex.exp (2 * Real.pi * Complex.I / q) ^ n, ?_, ?_⟩
          · rw [Polynomial.mem_nthRootsFinset hq, pow_right_comm,
              (Complex.isPrimitiveRoot_exp q hq.ne').pow_eq_one, one_pow]
          · rw [map_pow]
            exact hn
        · rintro ⟨a, ha, rfl⟩
          rw [← map_pow, hs a ha, map_one]
      rw [he, Finset.prod_image (C_injective (Fin 4) ℂ).injOn]
    have h := Ideal.mem_map_of_mem φ (hm k i)
    rw [hfac, map_mul, map_mul, map_prod] at h
    simp only [map_sub, map_mul, mul_assoc] at h
    exact (J.unit_mul_mem_iff_mem ht).mp h
  have h : φ (ps m) ∈ J := by
    simp only [ps, map_sum, map_pow]
    refine phase_all q m hscalar J f t ht x ?_ (insert 0 s) ?_ hp Finset.univ ?_
    · simpa only [ps, map_sum, map_pow, x] using Ideal.mem_map_of_mem φ h2
    · intro a ha
      exact (Finset.mem_insert.mp ha).imp id (hs a)
    · simp
  obtain ⟨m, hm', hm''⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
    (Submonoid.powers (X k)) S L (ps m)).mp h
  obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hm'
  exact ⟨n, hm''⟩

/-- Away from any one coordinate hyperplane, the quadratic sum and the
pairwise phase relations for an odd exponent imply the linear sum. -/
theorem phase_sum (q : ℕ) (hq : Odd q) (L : Ideal R) (h2 : ps 2 ∈ L)
    (hm : ∀ i j : Fin 4, X i * X j * (X j ^ q - X i ^ q) ∈ L)
    (k : Fin 4) : ∃ n : ℕ, X k ^ n * ps 1 ∈ L := by
  refine phase_transfer q 1 hq.pos ?_ L h2 hm k
  intro z hz h
  simpa only [pow_one] using (phase_scalar q hq z hz).mp h

/-- For twice an odd exponent, apply the same automorphism to the squared phases. -/
theorem phase_four (q : ℕ) (hq : q % 4 = 2) (L : Ideal R) (h2 : ps 2 ∈ L)
    (hm : ∀ i j : Fin 4, X i * X j * (X j ^ q - X i ^ q) ∈ L)
    (k : Fin 4) : ∃ n : ℕ, X k ^ n * ps 4 ∈ L := by
  refine phase_transfer q 4 (by omega) ?_ L h2 hm k
  intro z hz h
  have hd : Odd (q / 2) := ⟨q / 4, by omega⟩
  have hy : ∀ i, z i ^ 2 = 0 ∨ (z i ^ 2) ^ (q / 2) = 1 := by
    intro i
    rcases hz i with he | he
    · left
      simp [he]
    · right
      rw [← pow_mul, show 2 * (q / 2) = q by omega, he]
  simpa only [← pow_mul] using (phase_scalar (q / 2) hd (fun i => z i ^ 2) hy).mpr h

/-- At exponent two the squares are zero or one, so a vanishing quadratic
sum forces every phase to be zero. -/
theorem phase_unit (L : Ideal R) (h2 : ps 2 ∈ L)
    (hm : ∀ i j : Fin 4, X i * X j * (X j ^ 2 - X i ^ 2) ∈ L)
    (k : Fin 4) : ∃ n : ℕ, X k ^ n * ps 1 ∈ L := by
  refine phase_transfer 2 1 (by decide) ?_ L h2 hm k
  intro z hz h
  have hn : ∀ i ∈ Finset.univ, 0 ≤ (z i ^ 2).re := by
    intro i _
    rcases hz i with he | he <;> simp [he]
  have he : ∑ i, (z i ^ 2).re = 0 := by
    rw [← Complex.re_sum, h, Complex.zero_re]
  apply Finset.sum_eq_zero
  intro i hi
  have ht := (Finset.sum_eq_zero_iff_of_nonneg hn).mp he i hi
  rcases hz i with hz' | hz'
  · simp [hz']
  · simp [hz'] at ht

/-- Newton's identities on the four squared coordinates, evaluated at one of them. -/
private theorem phase_newton (k : Fin 4) :
    (24 : R) * X k ^ 8 =
      (24 * X k ^ 6 - 12 * ps 2 * X k ^ 4 + 4 * ps 2 ^ 2 * X k ^ 2 -
        ps 2 ^ 3 + 6 * ps 2 * ps 4 - 8 * ps 6) * ps 2 +
      (12 * X k ^ 4 - 12 * ps 2 * X k ^ 2 - 3 * ps 4) * ps 4 +
      (8 * X k ^ 2) * ps 6 + 6 * ps 8 := by
  obtain hk | hk | hk | hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  all_goals rw [hk]; simp only [ps, Fin.sum_univ_four]; ring

/-- If neither three nor four divides the phase exponent, every coordinate
has a power in the ideal. -/
theorem phase_clear (q : ℕ) (hq : 0 < q) (h4 : ¬ 4 ∣ q) (h3 : ¬ 3 ∣ q)
    (L : Ideal R) (h2 : ps 2 ∈ L)
    (hm : ∀ i j : Fin 4, X i * X j * (X j ^ q - X i ^ q) ∈ L)
    (k : Fin 4) : ∃ m : ℕ, X k ^ m ∈ L := by
  let d := if q % 2 = 0 then q / 2 else q
  rw [Nat.dvd_iff_mod_eq_zero] at h4 h3
  have hd : Odd d := ⟨d / 2, by unfold d; split <;> omega⟩
  have hdc : Nat.Coprime 3 d := by
    rw [Nat.prime_three.coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero]
    unfold d
    split <;> omega
  let S := Localization.Away (X k : R)
  let φ := algebraMap R S
  let J := (L.map φ).comap φ
  have hp : ∀ m : ℕ, 0 < m → m.Coprime d → ps (2 * m) ∈ J := by
    intro m hm' hc
    apply (IsLocalization.algebraMap_mem_map_algebraMap_iff
      (Submonoid.powers (X k)) S L (ps (2 * m))).mpr
    have hs : ∀ z : Fin 4 → ℂ, (∀ i, z i = 0 ∨ z i ^ q = 1) →
        (∑ i, z i ^ 2 = 0) → ∑ i, z i ^ (2 * m) = 0 := by
      intro z hz h
      have hy : ∀ i, z i ^ 2 = 0 ∨ (z i ^ 2) ^ d = 1 := by
        intro i
        rcases hz i with he | he
        · left
          simp [he]
        · right
          rw [← pow_mul]
          unfold d
          split
          · rw [show 2 * (q / 2) = q by omega, he]
          · rw [mul_comm, pow_mul, he, one_pow]
      simpa only [← pow_mul] using
        (phase_scalar_pow d m hd.pos hm' hc (fun i => z i ^ 2) hy).mpr h
    obtain ⟨n, hn⟩ := phase_transfer q (2 * m) hq hs L h2 hm k
    exact ⟨X k ^ n, ⟨n, rfl⟩, hn⟩
  have hp2 : ps 2 ∈ J := Ideal.mem_map_of_mem φ h2
  have hp4 : ps 4 ∈ J := hp 2 (by decide) hd.coprime_two_left
  have hp6 : ps 6 ∈ J := hp 3 (by decide) hdc
  have hp8 : ps 8 ∈ J := hp 4 (by decide) (hd.coprime_two_left.pow_left 2)
  have hu : IsUnit (24 : R) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (24 : ℂ) ≠ 0)).map
      (C : ℂ →+* R)
  have h : X k ^ 8 ∈ J := by
    apply (J.unit_mul_mem_iff_mem hu).mp
    rw [phase_newton]
    exact J.add_mem (J.add_mem (J.add_mem (J.mul_mem_left _ hp2) (J.mul_mem_left _ hp4))
      (J.mul_mem_left _ hp6)) (J.mul_mem_left _ hp8)
  obtain ⟨u, hu', hu''⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
    (Submonoid.powers (X k)) S L (X k ^ 8)).mp h
  obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hu'
  exact ⟨n + 8, by rw [pow_add]; exact hu''⟩

end PowerSum
