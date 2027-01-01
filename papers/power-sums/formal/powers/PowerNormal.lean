module

public import Mathlib.FieldTheory.FinTrdeg
public import Mathlib.Algebra.MvPolynomial.PDeriv

@[expose] public section

noncomputable section
namespace PowerSum
open MvPolynomial

variable {ι K F : Type} [Fintype ι] [Field K] [Field F] [Algebra K F]

/-- A family of the same size over which the original basis is algebraic is again a basis. -/
theorem transfer_basis {x y : ι → F} (hx : IsTranscendenceBasis K x)
    (h : ∀ i, IsAlgebraic (Algebra.adjoin K (Set.range y)) (x i)) :
    IsTranscendenceBasis K y := by
  let : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range y)) F :=
    ⟨fun z => (hx.isAlgebraic.isAlgebraic z).adjoin_of_forall_isAlgebraic
      (fun _ hmem => by
        obtain ⟨i, rfl⟩ := hmem.1
        exact h i)⟩
  exact Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite K y
    hx.cardinalMk_eq_trdeg.le

/-- No nontrivial sparse polynomial with at most as many terms as independent
nodes can vanish at every node. Normalize one coefficient to one and count
transcendence degree. -/
private theorem sparse_zero {x : ι → F} (hx : IsTranscendenceBasis K x)
    (b : ι → ℕ) (hb : Function.Injective b) (d : ι → F)
    (h : ∀ i, ∑ j, d j * x i ^ b j = 0) : ∀ j, d j = 0 := by
  intro j
  by_contra hj
  let u : ι → F := fun i => (d j)⁻¹ * d i
  have uj : u j = 1 := inv_mul_cancel₀ hj
  let S := Algebra.adjoin K (Set.range u)
  let v : ι → S := fun i => ⟨u i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have vj : v j = 1 := Subtype.ext uj
  let P : Polynomial S := ∑ i, Polynomial.C (v i) * Polynomial.X ^ b i
  have pcoeff : P.coeff (b j) = 1 := by
    unfold P
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
    · simp [vj]
    · intro i _ hi
      simp [hb.eq_iff, Ne.symm hi]
    · simp
  have pn : P ≠ 0 := by
    intro hp
    simp [hp] at pcoeff
  have hu : IsTranscendenceBasis K u := by
    refine transfer_basis hx fun i => ⟨P, pn, ?_⟩
    simp only [P, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    change ∑ l, ((d j)⁻¹ * d l) * x i ^ b l = 0
    simp only [mul_assoc, ← Finset.mul_sum, h, mul_zero]
  have htr := hu.1.transcendental j
  rw [uj] at htr
  exact htr (by simpa only [map_one] using isAlgebraic_algebraMap (A := F) (1 : K))

section Relations

variable {σ : Type}

private theorem totalDegree_pderiv_lt {P : MvPolynomial σ K} {i : σ}
    (hne : pderiv i P ≠ 0) : (pderiv i P).totalDegree < P.totalDegree := by
  classical
  have hd (s : σ →₀ ℕ) (hs : s ∈ (pderiv i P).support) :
      s.sum (fun _ e => e) < P.totalDegree := by
    rw [mem_support_iff, coeff_pderiv] at hs
    have h := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hs))
    rw [Finsupp.sum_add_index (by intros; rfl) (by intros; rfl)] at h
    simpa using h
  have hpos : 0 < P.totalDegree := by
    obtain ⟨s, hs⟩ := (support_nonempty.mpr hne)
    exact lt_of_le_of_lt (Nat.zero_le _) (hd s hs)
  have hle : (pderiv i P).totalDegree ≤ P.totalDegree - 1 := by
    refine Finset.sup_le fun s hs => ?_
    exact Nat.le_sub_one_of_lt (hd s hs)
  omega

variable [CharZero K]

private theorem is_constant_of_partials_zero {P : MvPolynomial σ K}
    (h : ∀ i, pderiv i P = 0) : P = C (P.coeff 0) := by
  classical
  ext s
  by_cases hs : s = 0
  · simp [hs]
  have hex : ∃ i, s i ≠ 0 := by
    by_contra! he
    exact hs (Finsupp.ext he)
  obtain ⟨i, hi⟩ := hex
  let t := s - Finsupp.single i 1
  have he := coeff_pderiv (i := i) P t
  have ht : t + Finsupp.single i 1 = s := Finsupp.sub_add_single_one_cancel hi
  rw [h i, ht] at he
  change (0 : K) = _ at he
  have hc : (↑(t i) + 1 : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (t i)
  have hz := (mul_eq_zero.mp he.symm).resolve_right hc
  simp [hz, hs]

/-- In characteristic zero a nonzero polynomial of minimum total degree
vanishing at a point has a nonzero gradient there. -/
private theorem relation_with_gradient (z : σ → F) (h : ¬ AlgebraicIndependent K z) :
    ∃ P : MvPolynomial σ K, aeval z P = 0 ∧ ∃ i, aeval z (pderiv i P) ≠ 0 := by
  classical
  rw [algebraicIndependent_iff] at h
  push Not at h
  have hex : ∃ n : ℕ, ∃ P : MvPolynomial σ K,
      aeval z P = 0 ∧ P ≠ 0 ∧ P.totalDegree = n := by
    obtain ⟨P, hP, hn⟩ := h
    exact ⟨_, P, hP, hn, rfl⟩
  obtain ⟨P, hP, hn, hdeg⟩ := Nat.find_spec hex
  refine ⟨P, hP, ?_⟩
  by_contra! hzero
  have hp : ∀ i, pderiv i P = 0 := by
    intro i
    by_contra hi
    have hlt := totalDegree_pderiv_lt hi
    rw [hdeg] at hlt
    exact hlt.not_ge (Nat.find_min' hex ⟨pderiv i P, hzero i, hi, rfl⟩)
  have hc := is_constant_of_partials_zero hp
  rw [hc, aeval_C] at hP
  have hh : P.coeff 0 = 0 := (map_eq_zero_iff (algebraMap K F) (algebraMap K F).injective).mp hP
  exact hn (hc.trans (by rw [hh, C_0]))

end Relations

section ChainRule

variable {σ : Type} [Fintype σ]

omit [Fintype ι] in
private theorem chain_rule (P : MvPolynomial σ K) (g : σ → MvPolynomial ι K) (i : ι) :
    pderiv i (aeval g P) =
      ∑ j, aeval g (pderiv j P) * pderiv i (g j) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hp hq =>
    simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X P j hp =>
    rw [map_mul, aeval_X, pderiv_mul, hp, Finset.sum_mul]
    simp only [pderiv_mul, pderiv_X, Pi.single_apply, map_add, map_mul, aeval_X,
      add_mul, Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => mul_right_comm _ _ _
    · simp [apply_ite (aeval (R := K) g), ite_mul, mul_ite]

private def powerPolynomial (w : ι → K) (l : ℕ) : MvPolynomial ι K :=
  ∑ i, C (w i) * X i ^ l

private def values (w : ι → K) (z : ι → F) (l : ℕ) : F :=
  ∑ i, algebraMap K F (w i) * z i ^ l

private theorem eval_powerPolynomial (w : ι → K) (z : ι → F) (l : ℕ) :
    aeval z (powerPolynomial w l) = values w z l := by
  simp [powerPolynomial, values]

private theorem pderiv_powerPolynomial (w : ι → K) (l : ℕ) (i : ι) :
    pderiv i (powerPolynomial w l) = C (w i) * ((l : MvPolynomial ι K) * X i ^ (l-1)) := by
  classical
  simp [powerPolynomial, Pi.single_apply, mul_ite]

/-- A relation on a tuple of weighted power sums gives the same linear relation
among the rows of the Jacobian at every independent inverse. -/
private theorem vanish_on_nodes (w : ι → K) (hw : ∀ i, w i ≠ 0) (z : ι → F)
    (hz : AlgebraicIndependent K z) (l : σ → ℕ) (hl : ∀ j, 0 < l j)
    (P : MvPolynomial σ K) (hP : aeval (values w z ∘ l) P = 0) :
    ∀ i, ∑ j, (aeval (values w z ∘ l) (pderiv j P) * l j) * z i ^ l j = 0 := by
  let g := powerPolynomial w ∘ l
  have hv : (fun j => aeval z (g j)) = values w z ∘ l :=
    funext fun j => eval_powerPolynomial w z (l j)
  have hzero : aeval g P = 0 :=
    algebraicIndependent_iff.mp hz _ (by rw [comp_aeval_apply, hv, hP])
  intro i
  have hchain := congrArg (aeval z) (chain_rule P g i)
  rw [hzero, map_zero, map_zero, map_sum] at hchain
  simp only [map_mul, comp_aeval_apply, hv] at hchain
  simp only [g, Function.comp_apply, pderiv_powerPolynomial, map_mul,
    map_pow, aeval_X, aeval_C, map_natCast] at hchain
  have hwi : algebraMap K F (w i) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap K F).injective).mpr (hw i)
  apply (mul_eq_zero_iff_left hwi).mp
  rw [Finset.mul_sum]
  refine Eq.trans ?_ ((congrArg (fun u => u * z i) hchain.symm).trans (zero_mul _))
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_lhs => rhs; rhs; rw [← Nat.sub_add_cancel (hl j), pow_succ]
  ac_rfl

end ChainRule

variable [CharZero K] [CharZero F]

/-- Any square subsystem of distinct positive power sums forms a transcendence basis. -/
private theorem sums_are_basis (x : ι → F) (hx : IsTranscendenceBasis K x)
    (w : ι → K) (hw : ∀ i, w i ≠ 0) (l : ι → ℕ)
    (hl : Function.Injective l) (hp : ∀ i, 0 < l i) :
    IsTranscendenceBasis K (values w x ∘ l) := by
  suffices h : AlgebraicIndependent K (values w x ∘ l) from
    h.isTranscendenceBasis_of_trdeg_le_of_finite hx.cardinalMk_eq_trdeg.ge
  by_contra h
  obtain ⟨P, hP, i, hi⟩ := relation_with_gradient (values w x ∘ l) h
  have hf := vanish_on_nodes w hw x hx.1 l hp P hP
  have he := sparse_zero hx l hl _ hf i
  exact (mul_ne_zero hi (Nat.cast_ne_zero.mpr (hp i).ne')) he

private theorem matching_basis (x y : ι → F) (hx : IsTranscendenceBasis K x)
    (w : ι → K) (hw : ∀ i, w i ≠ 0)
    (v : ι → K) (l : ι → ℕ)
    (hl : Function.Injective l) (hp : ∀ i, 0 < l i)
    (he : ∀ i, values w x (l i) = values v y (l i)) :
    IsTranscendenceBasis K y := by
  apply transfer_basis (sums_are_basis x hx w hw l hl hp)
  intro i
  rw [Function.comp_apply, he i]
  let S := Algebra.adjoin K (Set.range y)
  have hmem : values v y (l i) ∈ S :=
    S.sum_mem fun j _ => S.mul_mem (S.algebraMap_mem (v j))
      (S.pow_mem (Algebra.subset_adjoin ⟨j, rfl⟩) _)
  exact isAlgebraic_algebraMap (A := F) (⟨_, hmem⟩ : S)

omit [CharZero K] [CharZero F] in
private theorem normalize_relation {a : ℕ} {b : ι → ℕ}
    {u : F} {d : ι → F} (hu : u ≠ 0) {t : F} (ht : t ≠ 0)
    (h : u * t ^ a + ∑ j, d j * t ^ (a + b j) = 0) :
    1 + ∑ j, (u⁻¹ * d j) * t ^ b j = 0 := by
  apply (mul_eq_zero_iff_left (mul_ne_zero hu (pow_ne_zero a ht))).mp
  rw [mul_add, mul_one, Finset.mul_sum]
  refine Eq.trans ?_ h
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_add, ← mul_assoc, ← mul_assoc, mul_right_comm u, mul_inv_cancel₀ hu, one_mul]
  ac_rfl

/-- Given the values at one exponent and at a family of positive shifts, the
matching tuple is independent and both tuples lie on a single sparse polynomial
with constant coefficient one. -/
theorem pair_common_normal
    (a : ℕ) (ha : 0 < a) (b : ι → ℕ) (hb : Function.Injective b)
    (hp : ∀ i, 0 < b i) (w : ι → K) (hw : ∀ i, w i ≠ 0)
    (v : ι → K) (hv : ∀ i, v i ≠ 0)
    (x y : ι → F) (hx : IsTranscendenceBasis K x)
    (he : ∀ l : ℕ, l = a ∨ l ∈ Set.range (fun i => a + b i) →
      (∑ i, algebraMap K F (w i) * x i ^ l) = ∑ i, algebraMap K F (v i) * y i ^ l) :
    AlgebraicIndependent K y ∧ ∃ c : ι → F,
      (∀ i, 1 + ∑ j, c j * x i ^ b j = 0) ∧ (∀ i, 1 + ∑ j, c j * y i ^ b j = 0) := by
  classical
  let s : ι → ℕ := fun i => a + b i
  have hs : Function.Injective s := fun _ _ hij => hb (Nat.add_left_cancel hij)
  have hpos : ∀ i, 0 < s i := fun i => Nat.add_pos_right a (hp i)
  have hy := matching_basis x y hx w hw v s hs hpos (fun i => he _ (.inr ⟨i, rfl⟩))
  refine ⟨hy.1, ?_⟩
  let l : Option ι → ℕ := fun i => i.elim a s
  have hl : ∀ j, 0 < l j := by
    rintro (_ | j)
    · exact ha
    · exact hpos j
  have hxy : values w x ∘ l = values v y ∘ l := by
    funext i
    apply he
    cases i with
    | none => exact .inl rfl
    | some j => exact .inr ⟨j, rfl⟩
  have hdep : ¬ AlgebraicIndependent K (values w x ∘ l) := by
    intro hi
    have hcard := hi.cardinalMk_le_trdeg
    rw [← hx.cardinalMk_eq_trdeg, Cardinal.mk_fintype, Cardinal.mk_fintype,
      Fintype.card_option, Nat.cast_le] at hcard
    omega
  obtain ⟨P, hP, j, hj⟩ := relation_with_gradient (values w x ∘ l) hdep
  let d : Option ι → F := fun k => aeval (values w x ∘ l) (pderiv k P) * l k
  have hrelx : ∀ i, d none * x i ^ a + ∑ k, d (some k) * x i ^ s k = 0 := by
    intro i
    have h := vanish_on_nodes w hw x hx.1 l hl P hP i
    rw [Fintype.sum_option] at h
    exact h
  have hrely : ∀ i, d none * y i ^ a + ∑ k, d (some k) * y i ^ s k = 0 := by
    intro i
    have h := vanish_on_nodes v hv y hy.1 l hl P (hxy ▸ hP) i
    rw [← hxy, Fintype.sum_option] at h
    exact h
  have hd : d none ≠ 0 := by
    intro h0
    have hz : ∀ i, ∑ k, d (some k) * x i ^ s k = 0 := by
      intro i
      simpa only [h0, zero_mul, zero_add] using hrelx i
    have hnonzero : d j ≠ 0 := mul_ne_zero hj (Nat.cast_ne_zero.mpr (hl j).ne')
    apply hnonzero
    cases j with
    | none => exact h0
    | some j => exact sparse_zero hx s hs (fun k => d (some k)) hz j
  exact ⟨fun i => (d none)⁻¹ * d (some i),
    fun i => normalize_relation hd (hx.1.ne_zero i) (hrelx i),
    fun i => normalize_relation hd (hy.1.ne_zero i) (hrely i)⟩

theorem common_normal
    (a : ℕ) (ha : 0 < a) (b : ι → ℕ) (hb : Function.Injective b)
    (hp : ∀ i, 0 < b i) (w : ι → K) (hw : ∀ i, w i ≠ 0)
    (x y : ι → F) (hx : IsTranscendenceBasis K x)
    (he : ∀ l : ℕ, l = a ∨ l ∈ Set.range (fun i => a + b i) →
      (∑ i, algebraMap K F (w i) * x i ^ l) = ∑ i, algebraMap K F (w i) * y i ^ l) :
    AlgebraicIndependent K y ∧ ∃ c : ι → F,
      (∀ i, 1 + ∑ j, c j * x i ^ b j = 0) ∧ (∀ i, 1 + ∑ j, c j * y i ^ b j = 0) :=
  pair_common_normal a ha b hb hp w hw w hw x y hx he

open scoped IntermediateField.algebraAdjoinAdjoin

omit [Fintype ι] [CharZero K] [CharZero F] in
private theorem generated_trdeg_le (K : Type) [Field K] [Algebra K F] (x : ι → F) :
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range x)) ≤ Cardinal.mk ι := by
  rw [← trdeg_add_eq K (Algebra.adjoin K (Set.range x)),
      (trdeg_eq_zero_iff (R := Algebra.adjoin K (Set.range x))).mpr (by infer_instance), add_zero]
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact (trdeg_le_of_surjective (aeval (R := K) x).rangeRestrict
    (aeval (R := K) x).rangeRestrict_surjective).trans
      ((MvPolynomial.trdeg_of_isDomain.trans (Cardinal.lift_id _)).le)

omit [CharZero K] [CharZero F] in
theorem basis_generated {x : ι → F} (hx : AlgebraicIndependent K x) :
    IsTranscendenceBasis K
      (fun i => (⟨x i, IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩ :
        IntermediateField.adjoin K (Set.range x))) := by
  apply AlgebraicIndependent.isTranscendenceBasis_of_trdeg_le_of_finite _ (generated_trdeg_le K x)
  exact AlgebraicIndependent.of_comp (IntermediateField.adjoin K (Set.range x)).val hx

private theorem independent_sums {x : ι → F} (hx : AlgebraicIndependent K x)
    (w : ι → K) (hw : ∀ i, w i ≠ 0) (s : ι → ℕ)
    (hs : Function.Injective s) (hp : ∀ i, 0 < s i) :
    AlgebraicIndependent K (values w x ∘ s) := by
  let E := IntermediateField.adjoin K (Set.range x)
  let z : ι → E := fun i => ⟨x i, IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩
  have h := sums_are_basis z (basis_generated hx) w hw s hs hp
  have eq : E.val ∘ (values w z ∘ s) = values w x ∘ s := by
    funext i
    simp only [Function.comp_apply, values, map_sum, map_mul, map_pow, AlgHom.commutes]
    rfl
  rw [← eq]
  exact h.1.map E.val.injective.injOn

/-- For an independent tuple, all coordinates of each matching tuple are
algebraic over the subalgebra generated by the original coordinates. -/
theorem pair_matching_isAlgebraic
    (a : ℕ) (ha : 0 < a) (b : ι → ℕ) (hb : Function.Injective b)
    (hp : ∀ i, 0 < b i) (w : ι → K) (hw : ∀ i, w i ≠ 0)
    (v : ι → K) (_hv : ∀ i, v i ≠ 0)
    (x y : ι → F) (hx : AlgebraicIndependent K x)
    (he : ∀ l : ℕ, l = a ∨ l ∈ Set.range (fun i => a + b i) →
      (∑ i, algebraMap K F (w i) * x i ^ l) = ∑ i, algebraMap K F (v i) * y i ^ l) :
    ∀ i, IsAlgebraic (Algebra.adjoin K (Set.range x)) (y i) := by
  let s : ι → ℕ := fun i => a + b i
  have hs : Function.Injective s := fun _ _ hij => hb (Nat.add_left_cancel hij)
  have hpos : ∀ i, 0 < s i := fun i => add_pos ha (hp i)
  let u := values w x ∘ s
  have hu : AlgebraicIndependent K u := independent_sums hx w hw s hs hpos
  let E := IntermediateField.adjoin K (Set.range y)
  have hmem (j : ι) : u j ∈ E := by
    change (∑ k, algebraMap K F (w k) * x k ^ s j) ∈ E
    rw [he _ (.inr ⟨j, rfl⟩)]
    exact E.sum_mem fun k _ => E.mul_mem (E.algebraMap_mem (v k))
      (E.toSubalgebra.pow_mem (IntermediateField.subset_adjoin K _ ⟨k, rfl⟩) _)
  intro i
  have halg : IsAlgebraic (Algebra.adjoin K (Set.range u)) (y i) := by
    by_contra ht
    let z : Option ι → E := fun o => o.elim
      ⟨y i, IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩
      (fun j => ⟨u j, hmem j⟩)
    have heq : E.val ∘ z = fun o : Option ι => o.elim (y i) u := by
      funext o
      cases o <;> rfl
    have hz : AlgebraicIndependent K z :=
      AlgebraicIndependent.of_comp E.val (heq.symm ▸ (hu.option_iff_transcendental _).mpr ht)
    have hcard := hz.cardinalMk_le_trdeg.trans (generated_trdeg_le K y)
    rw [Cardinal.mk_fintype, Cardinal.mk_fintype, Fintype.card_option, Nat.cast_le] at hcard
    omega
  apply halg.adjoin_of_forall_isAlgebraic
  intro z hz
  obtain ⟨j, rfl⟩ := hz.1
  let S := Algebra.adjoin K (Set.range x)
  have hm : u j ∈ S :=
    S.sum_mem fun k _ => S.mul_mem (S.algebraMap_mem (w k))
      (S.pow_mem (Algebra.subset_adjoin ⟨k, rfl⟩) _)
  exact isAlgebraic_algebraMap (A := F) (⟨_, hm⟩ : S)

theorem matching_isAlgebraic
    (a : ℕ) (ha : 0 < a) (b : ι → ℕ) (hb : Function.Injective b)
    (hp : ∀ i, 0 < b i) (w : ι → K) (hw : ∀ i, w i ≠ 0)
    (x y : ι → F) (hx : AlgebraicIndependent K x)
    (he : ∀ l : ℕ, l = a ∨ l ∈ Set.range (fun i => a + b i) →
      (∑ i, algebraMap K F (w i) * x i ^ l) = ∑ i, algebraMap K F (w i) * y i ^ l) :
    ∀ i, IsAlgebraic (Algebra.adjoin K (Set.range x)) (y i) :=
  pair_matching_isAlgebraic a ha b hb hp w hw w hw x y hx he

end PowerSum
