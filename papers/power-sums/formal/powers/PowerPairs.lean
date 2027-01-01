module

public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

@[expose] public section

/-!
# Transitivity on ordered pairs of roots in distinct power classes

For a generic sparse polynomial with constant term one, a pair of roots in
distinct classes lets us solve for two coefficients. Replacing those
coefficients by the roots gives a new transcendence basis. We choose the
same two coefficients for the source and target pairs.
-/

namespace PowerSum

variable {ι K F : Type} [Field K] [Field F] [Algebra K F]

/-- An isomorphism matching two transcendence bases extends across the
algebraic closure, and the extension fixes the ground field. -/
private theorem match_bases [IsAlgClosed F] {x y : ι → F}
    (hx : IsTranscendenceBasis K x) (hy : IsTranscendenceBasis K y) :
    ∃ e : F ≃ₐ[K] F, ∀ i, e (x i) = y i := by
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis x hx
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis y hy
  let f := hx.1.aevalEquiv.symm.trans hy.1.aevalEquiv
  let e := IsAlgClosure.equivOfEquiv F F f.toRingEquiv
  have he (P : MvPolynomial ι K) :
      e (MvPolynomial.aeval x P) = MvPolynomial.aeval y P := by
    rw [← hx.1.algebraMap_aevalEquiv, ← hy.1.algebraMap_aevalEquiv]
    unfold e
    rw [IsAlgClosure.equivOfEquiv_algebraMap]
    exact congrArg _ (show f (hx.1.aevalEquiv P) = hy.1.aevalEquiv P by
      rw [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply])
  have hK (k : K) : e (algebraMap K F k) = algebraMap K F k := by
    simpa only [MvPolynomial.aeval_C] using he (MvPolynomial.C k)
  refine ⟨AlgEquiv.ofCommutes e hK, fun i ↦ ?_⟩
  change e (x i) = y i
  simpa only [MvPolynomial.aeval_X] using he (MvPolynomial.X i)

variable [Fintype ι]

/-- If a list of the same finite length generates a field containing
the old transcendence basis, it too is a transcendence basis. -/
private theorem basis_of_generates {c d : ι → F}
    (hc : IsTranscendenceBasis K c)
    (h : ∀ i, c i ∈ IntermediateField.adjoin K (Set.range d)) :
    IsTranscendenceBasis K d := by
  have hcd (i : ι) : IsAlgebraic (Algebra.adjoin K (Set.range d)) (c i) := by
    apply IntermediateField.isAlgebraic_adjoin_iff.mp
    exact isAlgebraic_algebraMap
      (⟨c i, h i⟩ : IntermediateField.adjoin K (Set.range d))
  have : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range d)) F := by
    refine ⟨fun a ↦ (hc.isAlgebraic.isAlgebraic a).adjoin_of_forall_isAlgebraic ?_⟩
    rintro _ ⟨⟨i, rfl⟩, _⟩
    exact hcd i
  exact Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite K d
    hc.cardinalMk_eq_trdeg.le

omit [Field F] [Fintype ι] in
/-- Two nonconstant functions separate some common pair. -/
private theorem common_pair {f g : ι → F}
    (hf : ∃ p q, f p ≠ f q) (hg : ∃ p q, g p ≠ g q) :
    ∃ p q, f p ≠ f q ∧ g p ≠ g q := by
  obtain ⟨p, q, hpq⟩ := hf
  by_cases h : g p = g q
  · obtain ⟨i, j, hij⟩ := hg
    have ht : ∃ t, g t ≠ g p := by
      by_cases hi : g i = g p
      · exact ⟨j, fun hj ↦ hij (hi.trans hj.symm)⟩
      · exact ⟨i, hi⟩
    obtain ⟨t, ht⟩ := ht
    by_cases he : f t = f p
    · exact ⟨t, q, he ▸ hpq, fun h' ↦ ht (h'.trans h.symm)⟩
    · exact ⟨t, p, he, ht⟩
  · exact ⟨p, q, hpq, h⟩

variable (b : ι → ℕ) (c : ι → F)

private theorem pair_root_ne_zero (hp : ∀ i, 0 < b i) {s : F}
    (hs : 1 + ∑ j, c j * s ^ b j = 0) : s ≠ 0 := by
  rintro rfl
  simp [zero_pow (hp _).ne'] at hs

/-- The two root equations eliminate all terms in column q. -/
private theorem pair_sum {r s : F}
    (hr : 1 + ∑ j, c j * r ^ b j = 0)
    (hs : 1 + ∑ j, c j * s ^ b j = 0) (q : ι) :
    ∑ i, c i * (r ^ b i * s ^ b q - s ^ b i * r ^ b q) = r ^ b q - s ^ b q := by
  simp only [mul_sub, ← mul_assoc, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← add_eq_zero_iff_neg_eq.mp hr, ← add_eq_zero_iff_neg_eq.mp hs]
  ring

private theorem ratios_nonconstant (hp : ∀ i, 0 < b i) {r s : F}
    (hr : 1 + ∑ j, c j * r ^ b j = 0)
    (hs : 1 + ∑ j, c j * s ^ b j = 0)
    (hrs : ∃ j, r ^ b j ≠ s ^ b j) :
    ∃ p q, r ^ b p / s ^ b p ≠ r ^ b q / s ^ b q := by
  obtain ⟨q, hq⟩ := hrs
  have hs0 := pair_root_ne_zero b c hp hs
  by_contra h
  apply sub_ne_zero.mpr hq
  rw [← pair_sum b c hr hs q]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  have he := (div_eq_div_iff (pow_ne_zero (b p) hs0) (pow_ne_zero (b q) hs0)).mp
    (of_not_not fun h' ↦ h ⟨p, q, h'⟩)
  rw [he, mul_comm (r ^ b q), sub_self, mul_zero]

section Elimination
variable [DecidableEq ι]

/-- Solve for the coefficient at p using the determinant of columns p and q.
The values of d at p and q can be arbitrary. -/
private theorem solve_coefficient (hp : ∀ i, 0 < b i) {r s : F}
    (hr : 1 + ∑ j, c j * r ^ b j = 0)
    (hs : 1 + ∑ j, c j * s ^ b j = 0)
    {p q : ι} (hpq : r ^ b p / s ^ b p ≠ r ^ b q / s ^ b q)
    {d : ι → F} (hd : ∀ i, i ≠ p → i ≠ q → d i = c i) :
    c p = (r ^ b q - s ^ b q - ∑ i ∈ Finset.univ.erase p,
        d i * (r ^ b i * s ^ b q - s ^ b i * r ^ b q)) /
      (r ^ b p * s ^ b q - s ^ b p * r ^ b q) := by
  have hs0 := pair_root_ne_zero b c hp hs
  have hn : r ^ b p * s ^ b q - s ^ b p * r ^ b q ≠ 0 := by
    apply sub_ne_zero.mpr
    rw [mul_comm (s ^ b p)]
    exact mt (div_eq_div_iff (pow_ne_zero _ hs0) (pow_ne_zero _ hs0)).mpr hpq
  rw [eq_div_iff hn, eq_sub_iff_add_eq]
  have h := pair_sum b c hr hs q
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)] at h
  refine Eq.trans ?_ h
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun i hi ↦ ?_)
  by_cases hiq : i = q
  · subst i
    rw [mul_comm (r ^ b q), sub_self, mul_zero, mul_zero]
  · rw [hd i (Finset.mem_erase.mp hi).1 hiq]

private theorem coefficient_mem (hp : ∀ i, 0 < b i) {r s : F}
    (hr : 1 + ∑ j, c j * r ^ b j = 0)
    (hs : 1 + ∑ j, c j * s ^ b j = 0)
    {p q : ι} (hpq : r ^ b p / s ^ b p ≠ r ^ b q / s ^ b q)
    {d : ι → F} (hd : ∀ i, i ≠ p → i ≠ q → d i = c i)
    (S : IntermediateField K F) (hrS : r ∈ S) (hsS : s ∈ S) (hdS : ∀ i, d i ∈ S) :
    c p ∈ S := by
  rw [solve_coefficient b c hp hr hs hpq hd]
  have hdet (i : ι) : r ^ b i * s ^ b q - s ^ b i * r ^ b q ∈ S :=
    S.sub_mem (S.mul_mem (pow_mem hrS _) (pow_mem hsS _))
      (S.mul_mem (pow_mem hsS _) (pow_mem hrS _))
  exact S.div_mem (S.sub_mem (S.sub_mem (pow_mem hrS _) (pow_mem hsS _))
    (S.sum_mem fun i _ ↦ S.mul_mem (hdS i) (hdet i))) (hdet p)

end Elimination

private theorem pair_basis (hp : ∀ i, 0 < b i) (hc : IsTranscendenceBasis K c)
    {r s : F} (hr : 1 + ∑ j, c j * r ^ b j = 0) (hs : 1 + ∑ j, c j * s ^ b j = 0)
    {p q : ι} (hpq : r ^ b p / s ^ b p ≠ r ^ b q / s ^ b q) :
    ∃ d : ι → F, IsTranscendenceBasis K d ∧ d p = r ∧ d q = s ∧
      ∀ i, i ≠ p → i ≠ q → d i = c i := by
  classical
  have hqp : q ≠ p := fun h ↦ hpq (by rw [h])
  let d : ι → F := fun i ↦ if i = p then r else if i = q then s else c i
  have hdp : d p = r := by simp [d]
  have hdq : d q = s := by simp [d, hqp]
  have hd (i : ι) (hi : i ≠ p) (hj : i ≠ q) : d i = c i := by simp [d, hi, hj]
  refine ⟨d, basis_of_generates hc ?_, hdp, hdq, hd⟩
  let S := IntermediateField.adjoin K (Set.range d)
  have hdS (i : ι) : d i ∈ S := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  have hrS : r ∈ S := hdp ▸ hdS p
  have hsS : s ∈ S := hdq ▸ hdS q
  intro i
  by_cases hi : i = p
  · rw [hi]
    exact coefficient_mem b c hp hr hs hpq hd S hrS hsS hdS
  by_cases hj : i = q
  · rw [hj]
    exact coefficient_mem b c hp hr hs hpq.symm (fun j h k ↦ hd j k h) S hrS hsS hdS
  rw [← hd i hi hj]
  exact hdS i

/-- The eliminated coefficient is the same rational expression on
both sides of the basis correspondence. -/
private theorem fix_pivot (hp : ∀ i, 0 < b i)
    {r s u v : F}
    (hr : 1 + ∑ j, c j * r ^ b j = 0) (hs : 1 + ∑ j, c j * s ^ b j = 0)
    (hu : 1 + ∑ j, c j * u ^ b j = 0) (hv : 1 + ∑ j, c j * v ^ b j = 0)
    {p q : ι} (hrs : r ^ b p / s ^ b p ≠ r ^ b q / s ^ b q)
    (huv : u ^ b p / v ^ b p ≠ u ^ b q / v ^ b q)
    {d d' : ι → F} (hd : ∀ i, i ≠ p → i ≠ q → d i = c i)
    (hd' : ∀ i, i ≠ p → i ≠ q → d' i = c i)
    {e : F ≃ₐ[K] F} (he : ∀ i, e (d i) = d' i)
    (her : e r = u) (hes : e s = v) : e (c p) = c p := by
  classical
  refine (congrArg e (solve_coefficient b c hp hr hs hrs hd)).trans ?_
  rw [solve_coefficient b c hp hu hv huv hd']
  simp only [map_div₀, map_sub, map_pow, map_mul, map_sum, he, her, hes]

/-- Two ordered pairs of roots of the generic polynomial are conjugate
over the coefficient field whenever each pair is separated by at least
one of the powers appearing in the polynomial. -/
theorem pair_transitive [IsAlgClosed F]
    (b : ι → ℕ) (_hb : Function.Injective b) (hp : ∀ i, 0 < b i)
    (c : ι → F) (hc : IsTranscendenceBasis K c) (r s u v : F)
    (hr : 1 + ∑ j, c j * r ^ b j = 0) (hs : 1 + ∑ j, c j * s ^ b j = 0)
    (hu : 1 + ∑ j, c j * u ^ b j = 0) (hv : 1 + ∑ j, c j * v ^ b j = 0)
    (hrs : ∃ j, r ^ b j ≠ s ^ b j) (huv : ∃ j, u ^ b j ≠ v ^ b j) :
    ∃ e : F ≃ₐ[K] F, e r = u ∧ e s = v ∧ ∀ i, e (c i) = c i := by
  obtain ⟨p, q, hpq, hpq'⟩ := common_pair
    (ratios_nonconstant b c hp hr hs hrs) (ratios_nonconstant b c hp hu hv huv)
  obtain ⟨d, hdb, hdp, hdq, hd⟩ := pair_basis b c hp hc hr hs hpq
  obtain ⟨d', hdb', hdp', hdq', hd'⟩ := pair_basis b c hp hc hu hv hpq'
  obtain ⟨e, he⟩ := match_bases hdb hdb'
  have her : e r = u := by rw [← hdp, he, hdp']
  have hes : e s = v := by rw [← hdq, he, hdq']
  refine ⟨e, her, hes, fun i ↦ ?_⟩
  by_cases hi : i = p
  · rw [hi]
    exact fix_pivot b c hp hr hs hu hv hpq hpq' hd hd' he her hes
  by_cases hj : i = q
  · rw [hj]
    exact fix_pivot b c hp hr hs hu hv hpq.symm hpq'.symm
      (fun j h k ↦ hd j k h) (fun j h k ↦ hd' j k h) he her hes
  rw [← hd i hi hj, he, hd' i hi hj, hd i hi hj]

end PowerSum
