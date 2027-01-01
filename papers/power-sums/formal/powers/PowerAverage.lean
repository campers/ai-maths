module

public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.FieldTheory.IsAlgClosed.Classification

@[expose] public section

/-! Finite averaging on the roots of a sparse polynomial. -/

namespace PowerSum

variable {ι F : Type} [Field F]

/-- Roots in the same class agree on all the exponent differences. -/
def same (b : ι → ℕ) (r s : F) : Prop := ∀ j, r ^ b j = s ^ b j

section Stabilizer

variable (K : Type) [Field K] [Algebra K F] (R : Finset F) (r : F)

/-- Restrict the stabilizer to the finite set of roots. The ambient field's
automorphism group need not be finite. -/
private def restrictions : Set (R → F) :=
  {f | ∃ e : F ≃ₐ[K] F, e r = r ∧ (∀ t, t ∈ R ↔ e t ∈ R) ∧ ∀ t : R, f t = e t}

private lemma finite_restrictions : (restrictions K R r).Finite := by
  have hf : {f : R → F | ∀ t, f t ∈ R}.Finite :=
    Set.Finite.pi' (κ := fun _ : R => F) (t := fun _ => (R : Set F))
      (fun _ => R.finite_toSet)
  apply hf.subset
  rintro f ⟨e, _, he, hf⟩ t
  rw [hf]
  exact (he _).mp t.property

private noncomputable def stabilizer : Finset (R → F) :=
  (finite_restrictions K R r).toFinset

private lemma mem_stabilizer (f : R → F) :
    f ∈ stabilizer K R r ↔
      ∃ e : F ≃ₐ[K] F, e r = r ∧ (∀ t, t ∈ R ↔ e t ∈ R) ∧ ∀ t : R, f t = e t :=
  Set.Finite.mem_toFinset _

private lemma stabilizer_ne_zero [CharZero F] :
    ((stabilizer K R r).card : F) ≠ 0 := by
  apply Nat.cast_ne_zero.mpr
  apply (Finset.card_pos.mpr _).ne'
  exact ⟨fun t => t.val, (mem_stabilizer K R r _).mpr
    ⟨AlgEquiv.refl, rfl, fun _ => Iff.rfl, fun _ => rfl⟩⟩

private noncomputable def powerTrace (a : ℕ) (t : R) : F :=
  ∑ f ∈ stabilizer K R r, f t ^ a

variable {K R r}

private lemma precomp_mem (e : F ≃ₐ[K] F) (her : e r = r)
    (he : ∀ t, t ∈ R ↔ e t ∈ R) (f : R → F) (hf : f ∈ stabilizer K R r) :
    (fun t : R => f ⟨e t, (he _).mp t.property⟩) ∈ stabilizer K R r := by
  obtain ⟨d, hdr, hd, hfd⟩ := (mem_stabilizer K R r f).mp hf
  exact (mem_stabilizer K R r _).mpr ⟨e.trans d, by rw [AlgEquiv.trans_apply, her, hdr],
    fun t => (he t).trans (hd (e t)), fun t => hfd _⟩

private lemma powerTrace_invariant (a : ℕ) (e : F ≃ₐ[K] F) (her : e r = r)
    (he : ∀ t, t ∈ R ↔ e t ∈ R) (s t : R) (hst : e s = t) :
    powerTrace K R r a t = powerTrace K R r a s := by
  have he' : ∀ u, u ∈ R ↔ e.symm u ∈ R := by
    intro u
    simpa only [AlgEquiv.apply_symm_apply] using (he (e.symm u)).symm
  apply Finset.sum_bij'
    (fun (f : R → F) _ (u : R) => f ⟨e u, (he _).mp u.property⟩)
    (fun (f : R → F) _ (u : R) => f ⟨e.symm u, (he' _).mp u.property⟩)
  · exact precomp_mem e her he
  · exact precomp_mem e.symm (by simpa only [her] using e.symm_apply_apply r) he'
  · intro f _
    funext u
    exact congrArg f (Subtype.ext (e.apply_symm_apply u))
  · intro f _
    funext u
    exact congrArg f (Subtype.ext (e.symm_apply_apply u))
  · intro f _
    change f t ^ a = f ⟨e s, _⟩ ^ a
    rw [show (⟨e s, (he _).mp s.property⟩ : R) = t from Subtype.ext hst]

private lemma root_sum_invariant (a : ℕ) (e : F ≃ₐ[K] F)
    (he : ∀ t, t ∈ R ↔ e t ∈ R) :
    (∑ t ∈ R, e t ^ a) = ∑ t ∈ R, t ^ a :=
  Finset.sum_equiv e.toEquiv he (fun _ _ => rfl)

private lemma powerTrace_total (K : Type) [Field K] [Algebra K F] (R : Finset F)
    (r : F) (a : ℕ) :
    (∑ t : R, powerTrace K R r a t) =
      (stabilizer K R r).card * ∑ t ∈ R, t ^ a := by
  unfold powerTrace
  rw [Finset.sum_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro f hf
  obtain ⟨e, _, he, hfe⟩ := (mem_stabilizer K R r f).mp hf
  simp only [hfe]
  exact (Finset.sum_coe_sort R (fun t => e t ^ a)).trans (root_sum_invariant a e he)

end Stabilizer

variable {K : Type} [Field K] [Algebra K F]

private lemma trace_not_constant [CharZero F] (R : Finset F) (r z : R) (a : ℕ)
    (hne : (r : F) ^ a ≠ (z : F) ^ a) (e : F ≃ₐ[K] F) (her : e r = z)
    (he : ∀ t, t ∈ R ↔ e t ∈ R) :
    ¬∀ t : R, powerTrace K R r a t = (stabilizer K R r).card * (r : F) ^ a := by
  intro hc
  have hsum := powerTrace_total K R r a
  simp only [hc, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at hsum
  rw [mul_left_comm] at hsum
  have hmean := mul_left_cancel₀ (stabilizer_ne_zero K R r) hsum
  have hmean' := congrArg e hmean
  rw [map_mul, map_natCast, map_pow, her, map_sum] at hmean'
  simp only [map_pow] at hmean'
  rw [root_sum_invariant a e he] at hmean'
  have : Nonempty R := ⟨r⟩
  exact hne (mul_left_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
    (hmean.trans hmean'.symm))

private lemma ratio_powers {b : ι → ℕ} {r s : F} (hr : r ≠ 0) (h : same b r s) :
    ∀ j, (s / r) ^ b j = 1 := by
  intro j
  rw [div_pow, ← h j, div_self (pow_ne_zero _ hr)]

private lemma fixed_scalar [IsAlgClosed K] (e : F ≃ₐ[K] F) {q : F} {n : ℕ}
    (hn : 0 < n) (hq : q ^ n = 1) : e q = q := by
  have ha : IsAlgebraic K q := IsAlgebraic.of_pow hn (hq ▸ isAlgebraic_one)
  have hbot : q ∈ (⊥ : IntermediateField K F) :=
    ha.isIntegral.mem_intermediateField_of_minpoly_splits ((IsAlgClosed.splits _).map _)
  obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.mp hbot
  exact e.commutes c

private lemma trace_mul (K : Type) [Field K] [Algebra K F] [IsAlgClosed K]
    {R : Finset F} (r : F) (a : ℕ) {q : F} {n : ℕ} (hn : 0 < n) (hq : q ^ n = 1)
    (s t : R) (ht : t.val = q * s.val) :
    powerTrace K R r a t = q ^ a * powerTrace K R r a s := by
  unfold powerTrace
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f hf
  obtain ⟨e, _, _, hfe⟩ := (mem_stabilizer K R r f).mp hf
  rw [hfe, hfe, ht, map_mul, mul_pow, fixed_scalar e hn hq]

private lemma trace_self (K : Type) [Field K] [Algebra K F] (R : Finset F)
    (r : R) (a : ℕ) :
    powerTrace K R r a r = (stabilizer K R r).card * (r : F) ^ a := by
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro f hf
  obtain ⟨e, her, _, hfe⟩ := (mem_stabilizer K R r f).mp hf
  rw [hfe, her]

/-- Subtracting the common trace outside the distinguished class isolates that
class. Within it the resulting function is a nonzero multiple of the power. -/
private lemma isolate [CharZero F] [IsAlgClosed K] (R : Finset F) (a : ℕ)
    (b : ι → ℕ) (k : ι) (hp : 0 < b k)
    (hμ : ∀ r ∈ R, ∀ ζ : F, (∀ j, ζ ^ b j = 1) → ζ * r ∈ R)
    (hpair : ∀ r ∈ R, ∀ s ∈ R, ∀ u ∈ R, ∀ v ∈ R, ¬same b r s → ¬same b u v →
      ∃ e : F ≃ₐ[K] F, e r = u ∧ e s = v ∧ ∀ t, t ∈ R ↔ e t ∈ R)
    (r z : R) (hr : (r : F) ≠ 0) (hz : ¬same b (r : F) z)
    (hne : (r : F) ^ a ≠ (z : F) ^ a) :
    ∃ c U : F, c ≠ 0 ∧
      (∀ t : R, same b (r : F) t →
        powerTrace K R r a t - U = c * (t : F) ^ a) ∧
      (∀ t : R, ¬same b (r : F) t → powerTrace K R r a t - U = 0) := by
  let U := powerTrace K R r a z
  let N : F := (stabilizer K R r).card
  have hout (t : R) (ht : ¬same b (r : F) t) : powerTrace K R r a t = U := by
    obtain ⟨e, her, hez, he⟩ := hpair r r.property z z.property r r.property t t.property hz ht
    exact powerTrace_invariant a e her he z t hez
  have hin (t : R) (ht : same b (r : F) t) :
      powerTrace K R r a t = N * (t : F) ^ a ∧ (U = 0 ∨ (t : F) ^ a = (r : F) ^ a) := by
    let q := (t : F) / r
    have hq : ∀ j, q ^ b j = 1 := ratio_powers hr ht
    have htr : (t : F) = q * r := (div_mul_cancel₀ _ hr).symm
    have htq := congrArg (fun x : F => x ^ a) htr
    rw [mul_pow] at htq
    constructor
    · rw [trace_mul K _ _ hp (hq k) r t htr, trace_self, htq, mul_left_comm]
    -- The translate of z is still outside. Thus U is fixed by multiplication
    -- by q^a, forcing either U = 0 or identical a-th powers in the class.
    let u : R := ⟨q * z, hμ z z.property q hq⟩
    have hu : ¬same b (r : F) u := by
      intro hs
      apply hz
      intro j
      have hj : (r : F) ^ b j = (q * (z : F)) ^ b j := hs j
      rwa [mul_pow, hq j, one_mul] at hj
    have hv : q ^ a * U = U :=
      (trace_mul K (r : F) a hp (hq k) z u rfl).symm.trans (hout u hu)
    by_cases hU : U = 0
    · exact Or.inl hU
    · right
      rw [htq, (mul_eq_right₀ hU).mp hv, one_mul]
  have hra : (r : F) ^ a ≠ 0 := pow_ne_zero _ hr
  have hdiff : N * (r : F) ^ a ≠ U := by
    intro heq
    obtain ⟨e, her, _, he⟩ := hpair r r.property z z.property z z.property r r.property hz
      (fun h => hz fun j => (h j).symm)
    apply trace_not_constant R r z a hne e her he
    intro t
    by_cases ht : same b (r : F) t
    · obtain ⟨htr, hU | hpow⟩ := hin t ht
      · exact (mul_ne_zero (stabilizer_ne_zero K R r) hra (heq.trans hU)).elim
      · rw [htr, hpow]
    · exact (hout t ht).trans heq.symm
  refine ⟨(N * (r : F) ^ a - U) / (r : F) ^ a, U,
    div_ne_zero (sub_ne_zero.mpr hdiff) hra, ?_, fun t ht => sub_eq_zero.mpr (hout t ht)⟩
  intro t ht
  obtain ⟨htr, hU | hpow⟩ := hin t ht
  · rw [htr, hU, sub_zero, sub_zero, mul_div_cancel_right₀ _ hra]
  · rw [htr, hpow, div_mul_cancel₀ _ hra]

private lemma trace_equation [Fintype ι] (R : Finset F) (a : ℕ) (r U : F)
    (w : ι → K) (x y : ι → R)
    (hsum : (∑ i, algebraMap K F (w i) * (x i : F) ^ a) =
      ∑ i, algebraMap K F (w i) * (y i : F) ^ a) :
    (∑ i, algebraMap K F (w i) * (powerTrace K R r a (x i) - U)) =
      ∑ i, algebraMap K F (w i) * (powerTrace K R r a (y i) - U) := by
  simp only [mul_sub, Finset.sum_sub_distrib, powerTrace, Finset.mul_sum]
  apply congrArg (· - ∑ i, algebraMap K F (w i) * U)
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f hf
  obtain ⟨e, _, _, hfe⟩ := (mem_stabilizer K R r f).mp hf
  simp only [hfe]
  simpa only [map_sum, map_mul, map_pow, AlgEquiv.commutes] using congrArg e hsum

/-- Finite averaging. Ordered pairs from different classes form one orbit
under the base-field automorphisms preserving the root set. If every positive
power separates the entries in each list, equality at a forces matching,
including the weighted a-th powers. -/
theorem average_match [Fintype ι] [Nontrivial ι] [CharZero F] [IsAlgClosed K]
    (R : Finset F) (a : ℕ) (ha : 0 < a) (b : ι → ℕ) (hp : ∀ i, 0 < b i)
    (hnz : ∀ r ∈ R, r ≠ 0)
    (hμ : ∀ r ∈ R, ∀ ζ : F, (∀ j, ζ ^ b j = 1) → ζ * r ∈ R)
    (hpair : ∀ r ∈ R, ∀ s ∈ R, ∀ u ∈ R, ∀ v ∈ R, ¬same b r s → ¬same b u v →
      ∃ e : F ≃ₐ[K] F, e r = u ∧ e s = v ∧ ∀ t, t ∈ R ↔ e t ∈ R)
    (w : ι → K) (hw : ∀ i, w i ≠ 0)
    (x y : ι → F) (hx : ∀ i, x i ∈ R) (hy : ∀ i, y i ∈ R)
    (hxk : ∀ k : ℕ, 0 < k → Function.Injective (fun i => x i ^ k))
    (hyk : ∀ k : ℕ, 0 < k → Function.Injective (fun i => y i ^ k))
    (hsum : (∑ i, algebraMap K F (w i) * x i ^ a) =
      ∑ i, algebraMap K F (w i) * y i ^ a) :
    ∀ i, ∃ j, same b (x i) (y j) ∧
      algebraMap K F (w i) * x i ^ a = algebraMap K F (w j) * y j ^ a := by
  intro i
  let X : ι → R := fun k => ⟨x k, hx k⟩
  let Y : ι → R := fun k => ⟨y k, hy k⟩
  have hr := hnz _ (hx i)
  obtain ⟨l, hli⟩ := exists_ne i
  have hsep (k : ι) (hki : k ≠ i) : ¬same b (x i) (x k) :=
    fun h => hki (hxk _ (hp i) (h i).symm)
  obtain ⟨c, U, hc, hin, hout⟩ := isolate R a b i (hp i) hμ hpair (X i) (X l)
    hr (hsep l hli) ((hxk a ha).ne hli.symm)
  have heq := trace_equation R a (x i) U w X Y hsum
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
    (fun k _ hki => by rw [hout (X k) (hsep k hki), mul_zero]),
    hin (X i) (fun _ => rfl), mul_left_comm] at heq
  have hex : ∃ j, same b (x i) (y j) := by
    by_contra h
    have h0 : ∀ j, ¬same b (x i) (y j) := fun j hj => h ⟨j, hj⟩
    rw [Finset.sum_eq_zero (fun j _ => by rw [hout (Y j) (h0 j), mul_zero])] at heq
    exact mul_ne_zero hc
      (mul_ne_zero ((map_ne_zero (algebraMap K F)).mpr (hw i)) (pow_ne_zero _ hr)) heq
  obtain ⟨j, hj⟩ := hex
  have hysep (k : ι) (hkj : k ≠ j) : ¬same b (x i) (y k) :=
    fun h => hkj (hyk _ (hp i) ((h i).symm.trans (hj i)))
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)
    (fun k _ hkj => by rw [hout (Y k) (hysep k hkj), mul_zero]),
    hin (Y j) hj, mul_left_comm (algebraMap K F (w j))] at heq
  exact ⟨j, hj, mul_left_cancel₀ hc heq⟩

end PowerSum

/-! ## Four-term vanishing sums for Kumar’s question -/

namespace PowerSum

variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]

private lemma four_trace (R : Finset F) (a : ℕ) (r : F) (X Y : Fin 2 → R)
    (hsum : (∑ i, (X i : F) ^ a) + (∑ i, (Y i : F) ^ a) = 0) :
    (∑ i, powerTrace K R r a (X i)) + (∑ i, powerTrace K R r a (Y i)) = 0 := by
  unfold powerTrace
  conv_lhs => arg 1; rw [Finset.sum_comm]
  conv_lhs => arg 2; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro f hf
  obtain ⟨e, _, _, hfe⟩ := (mem_stabilizer K R r f).mp hf
  simp only [hfe]
  simpa only [map_add, map_sum, map_pow, map_zero] using congrArg e hsum

omit [CharZero F] in
private lemma trace_hit {R : Finset F} {a : ℕ} {b : Fin 2 → ℕ}
    (r : R) (U : F) (hout : ∀ t : R, ¬same b (r : F) t → powerTrace K R r a t = U)
    (X : Fin 2 → R) (hX : Function.Injective (fun i => (X i : F) ^ b 0))
    (i : Fin 2) (hi : same b (r : F) (X i)) :
    (∑ j, powerTrace K R r a (X j)) = powerTrace K R r a (X i) + U := by
  have hsep (j : Fin 2) (hji : j ≠ i) : ¬same b (r : F) (X j) :=
    fun h => hji (hX ((h 0).symm.trans (hi 0)))
  rw [Fin.sum_univ_two]
  by_cases h : i = 0
  · subst i
    rw [hout _ (hsep 1 (by decide))]
  · rw [hout _ (hsep 0 (Ne.symm h)), Fin.eq_one_of_ne_zero i h, add_comm]

/-- If the exterior trace is a fixed scalar multiple of the trace at r,
the sum over the full root set is the same multiple adjusted for the
number of exterior roots. Transport to z forces that coefficient to vanish. -/
private lemma singleton_trace {R : Finset F} {a : ℕ} (r z : R)
    (hne : (r : F) ^ a ≠ (z : F) ^ a) (e : F ≃ₐ[K] F) (her : e r = z)
    (he : ∀ t, t ∈ R ↔ e t ∈ R) (d : F) (hd : e d = d)
    (hout : ∀ t : R, t ≠ r → powerTrace K R r a t = d * powerTrace K R r a r) :
    1 + ((R.card : F) - 1) * d = 0 := by
  classical
  let N : F := (stabilizer K R r).card
  let c : F := 1 + ((R.card : F) - 1) * d
  have hsum : (∑ t ∈ R, t ^ a) = c * (r : F) ^ a := by
    apply mul_left_cancel₀ (stabilizer_ne_zero K R r)
    rw [← powerTrace_total, ← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
    have hcard : ((Finset.univ.erase r).card : F) = (R.card : F) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_coe,
        Nat.cast_sub (Finset.card_pos.mpr ⟨r.val, r.property⟩), Nat.cast_one]
    rw [Finset.sum_congr rfl (fun t ht => hout t (Finset.mem_erase.mp ht).1),
      Finset.sum_const, nsmul_eq_mul, hcard, trace_self]
    unfold c
    ring
  have hsum' := congrArg e hsum
  rw [map_sum, map_mul, map_pow, her] at hsum'
  simp only [map_pow, c, map_add, map_one, map_mul, map_sub, map_natCast, hd] at hsum'
  rw [root_sum_invariant a e he] at hsum'
  exact (mul_eq_mul_left_iff.mp (hsum.symm.trans hsum')).resolve_left hne

private lemma two_trace_nonzero {R : Finset F} {a : ℕ} (ha : 0 < a) (X Y : Fin 2 → R)
    (hX : ∀ k : ℕ, 0 < k → Function.Injective (fun i => (X i : F) ^ k))
    (hY : ∀ k : ℕ, 0 < k → Function.Injective (fun i => (Y i : F) ^ k))
    (hsum : (∑ i, (X i : F) ^ a) + (∑ i, (Y i : F) ^ a) = 0) :
    R.card ≠ 2 := by
  intro h
  have hbij (Z : Fin 2 → R) (hZ : Function.Injective (fun i => (Z i : F) ^ a)) :
      Function.Bijective Z := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j hij => hZ ?_, ?_⟩
    · exact congrArg (fun t : R => (t : F) ^ a) hij
    · rw [Fintype.card_fin, Fintype.card_coe, h]
  have hxy : (∑ i, (X i : F) ^ a) = ∑ i, (Y i : F) ^ a :=
    (Equiv.sum_comp (Equiv.ofBijective _ (hbij X (hX _ ha))) (fun t : R => (t : F) ^ a)).trans
      (Equiv.sum_comp (Equiv.ofBijective _ (hbij Y (hY _ ha))) (fun t : R => (t : F) ^ a)).symm
  rw [← hxy, ← two_mul, mul_eq_zero, Fin.sum_univ_two] at hsum
  have hneg := add_eq_zero_iff_neg_eq.mp (hsum.resolve_left two_ne_zero)
  apply (hX (a * 2) (by omega)).ne (show (0 : Fin 2) ≠ 1 from by decide)
  rw [pow_mul, pow_mul, ← hneg, neg_sq]

/-- A vanishing sum of four powers from two separated pairs of roots.
Either the common shift divisor is even or the four roots exhaust the set. -/
theorem four_average [IsAlgClosed K] (R : Finset F) (a : ℕ) (ha : 0 < a)
    (b : Fin 2 → ℕ) (hp : ∀ i, 0 < b i) (hg : Nat.gcd a (Nat.gcd (b 0) (b 1)) = 1)
    (hnz : ∀ r ∈ R, r ≠ 0)
    (hμ : ∀ r ∈ R, ∀ ζ : F, (∀ j, ζ ^ b j = 1) → ζ * r ∈ R)
    (hpair : ∀ r ∈ R, ∀ s ∈ R, ∀ u ∈ R, ∀ v ∈ R, ¬same b r s → ¬same b u v →
      ∃ e : F ≃ₐ[K] F, e r = u ∧ e s = v ∧ ∀ t, t ∈ R ↔ e t ∈ R)
    (x y : Fin 2 → F) (hx : ∀ i, x i ∈ R) (hy : ∀ i, y i ∈ R)
    (hxk : ∀ k : ℕ, 0 < k → Function.Injective (fun i => x i ^ k))
    (hyk : ∀ k : ℕ, 0 < k → Function.Injective (fun i => y i ^ k))
    (hsum : (∑ i, x i ^ a) + (∑ i, y i ^ a) = 0) :
    Nat.gcd (b 0) (b 1) % 2 = 0 ∨
      (Nat.gcd (b 0) (b 1) = 1 ∧ R.card = 4 ∧
        (∀ t ∈ R, (∃ i, x i = t) ∨ (∃ i, y i = t)) ∧ (∀ i j, x i ≠ y j)) := by
  let X : Fin 2 → R := fun i => ⟨x i, hx i⟩
  let Y : Fin 2 → R := fun i => ⟨y i, hy i⟩
  let g := Nat.gcd (b 0) (b 1)
  have hdiv (i : Fin 2) : g ∣ b i := by
    fin_cases i
    · exact Nat.gcd_dvd_left _ _
    · exact Nat.gcd_dvd_right _ _
  have hratio (r t : R) (h : same b (r : F) t) : ((t : F) / r) ^ g = 1 := by
    have hq := ratio_powers (hnz _ r.property) h
    exact orderOf_dvd_iff_pow_eq_one.mp
      (Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr (hq 0))
        (orderOf_dvd_iff_pow_eq_one.mpr (hq 1)))
  have hout (r z : R) (hz : ¬same b (r : F) z) (t : R) (ht : ¬same b (r : F) t) :
      powerTrace K R r a t = powerTrace K R r a z := by
    obtain ⟨e, her, hez, he⟩ := hpair r r.property z z.property r r.property t t.property hz ht
    exact powerTrace_invariant a e her he z t hez
  have htrace (r : R) :
      (∑ i, powerTrace K R r a (X i)) + (∑ i, powerTrace K R r a (Y i)) = 0 :=
    four_trace R a r X Y hsum
  by_cases hg1 : g = 1
  · right
    have hsep (r t : R) (h : t ≠ r) : ¬same b (r : F) t := by
      intro ht
      have hq := hratio r t ht
      rw [hg1, pow_one] at hq
      exact h (Subtype.ext ((div_eq_one_iff_eq (hnz _ r.property)).mp hq))
    have hcard := two_trace_nonzero ha X Y hxk hyk hsum
    have hocc (r : R) :
        ((∃ i, x i = r) ∨ (∃ i, y i = r)) ∧ ¬((∃ i, x i = r) ∧ (∃ i, y i = r)) := by
      have hz : ∃ z : R, (r : F) ^ a ≠ (z : F) ^ a := by
        by_contra! h
        exact (hxk a ha).ne (show (0 : Fin 2) ≠ 1 from by decide)
          ((h (X 0)).symm.trans (h (X 1)))
      obtain ⟨z, hne⟩ := hz
      have hzr : z ≠ r := fun h => hne (by rw [h])
      obtain ⟨e, her, _, he⟩ := hpair r r.property z z.property z z.property r r.property
        (hsep r z hzr) (hsep z r hzr.symm)
      let U := powerTrace K R r a z
      have hout' (t : R) (ht : t ≠ r) : powerTrace K R r a t = U :=
        hout r z (hsep r z hzr) t (hsep r t ht)
      have heq := htrace r
      constructor
      · by_contra h
        have hX (i : Fin 2) : X i ≠ r := fun hi => h (Or.inl ⟨i, congrArg Subtype.val hi⟩)
        have hY (i : Fin 2) : Y i ≠ r := fun hi => h (Or.inr ⟨i, congrArg Subtype.val hi⟩)
        simp only [Fin.sum_univ_two, hout' _ (hX _), hout' _ (hY _)] at heq
        have hU : U = 0 := by
          linear_combination heq / 4
        have h0 := singleton_trace r z hne e her he 0 (map_zero e)
          (fun t ht => by rw [hout' _ ht, hU, zero_mul])
        simp at h0
      · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
        have hi' : X i = r := Subtype.ext hi
        have hj' : Y j = r := Subtype.ext hj
        have hU (t : R) (ht : ¬same b (r : F) t) : powerTrace K R r a t = U :=
          hout r z (hsep r z hzr) t ht
        rw [trace_hit r U hU X (hxk _ (hp 0)) i (by rw [hi']; exact fun _ => rfl),
          trace_hit r U hU Y (hyk _ (hp 0)) j (by rw [hj']; exact fun _ => rfl),
          hi', hj', ← two_mul, mul_eq_zero] at heq
        have hU' : U = -powerTrace K R r a r :=
          (add_eq_zero_iff_neg_eq.mp (heq.resolve_left two_ne_zero)).symm
        have h2 := singleton_trace r z hne e her he (-1) (by rw [map_neg, map_one])
          (fun t ht => by rw [hout' _ ht, hU', neg_one_mul])
        apply hcard
        have h2' : (R.card : F) = 2 := by linear_combination -h2
        exact_mod_cast h2'
    have hcover (t : F) (ht : t ∈ R) := (hocc ⟨t, ht⟩).1
    have hdisj (i j : Fin 2) : x i ≠ y j :=
      fun h => (hocc (X i)).2 ⟨⟨i, rfl⟩, ⟨j, h.symm⟩⟩
    let Z := Sum.elim X Y
    have hbij : Function.Bijective Z := by
      constructor
      · rintro (i | i) (j | j) h
        · exact congrArg Sum.inl (hxk a ha (congrArg (fun t : R => (t : F) ^ a) h))
        · exact (hdisj i j (congrArg Subtype.val h)).elim
        · exact (hdisj j i (congrArg Subtype.val h).symm).elim
        · exact congrArg Sum.inr (hyk a ha (congrArg (fun t : R => (t : F) ^ a) h))
      · intro t
        obtain ⟨i, hi⟩ | ⟨j, hj⟩ := (hocc t).1
        · exact ⟨Sum.inl i, Subtype.ext hi⟩
        · exact ⟨Sum.inr j, Subtype.ext hj⟩
    refine ⟨hg1, ?_, hcover, hdisj⟩
    have h := Fintype.card_of_bijective hbij
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe] at h
    exact h.symm
  · left
    have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ (hp 0)
    have : CharZero K := (algebraMap K F).charZero
    have : NeZero (g : K) := ⟨Nat.cast_ne_zero.mpr hg0.ne'⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K g
    let q := algebraMap K F ζ
    have hq : IsPrimitiveRoot q g := hζ.map_of_injective (algebraMap K F).injective
    have hqa : q ^ a ≠ 1 := by
      intro h
      apply hg1
      exact Nat.dvd_one.mp (hg ▸ Nat.dvd_gcd (hq.dvd_of_pow_eq_one _ h) (dvd_refl g))
    have hqb (i : Fin 2) : q ^ b i = 1 := (hq.pow_eq_one_iff_dvd _).mpr (hdiv i)
    let r := X 0
    have hzero (t : R) (ht : ¬same b (r : F) t) : powerTrace K R r a t = 0 := by
      let u : R := ⟨q * t, hμ t t.property q hqb⟩
      have hu : ¬same b (r : F) u := by
        intro h
        apply ht
        intro i
        have hi : (r : F) ^ b i = (q * (t : F)) ^ b i := h i
        rwa [mul_pow, hqb, one_mul] at hi
      have h := (trace_mul K (r : F) a hg0 hq.pow_eq_one t u rfl).symm.trans
        (hout r t ht u hu)
      by_contra hne
      exact hqa ((mul_eq_right₀ hne).mp h)
    have heq := htrace r
    rw [trace_hit r 0 hzero X (hxk _ (hp 0)) 0 (fun _ => rfl),
      add_zero, trace_self] at heq
    have hnr := hnz _ r.property
    have hn := stabilizer_ne_zero K R r
    have hex : ∃ j, same b (r : F) (Y j) := by
      by_contra h
      rw [Finset.sum_eq_zero (fun j _ => hzero (Y j) (fun hj => h ⟨j, hj⟩)), add_zero] at heq
      exact mul_ne_zero hn (pow_ne_zero _ hnr) heq
    obtain ⟨j, hj⟩ := hex
    let v := (Y j : F) / r
    have hv : v ^ g = 1 := hratio r (Y j) hj
    have hvj : (Y j : F) = v * r := (div_mul_cancel₀ _ hnr).symm
    rw [trace_hit r 0 hzero Y (hyk _ (hp 0)) j hj, add_zero, trace_mul K _ _ hg0 hv r (Y j) hvj,
      trace_self] at heq
    have hvneg : v ^ a = -1 := by
      apply mul_right_cancel₀ (mul_ne_zero hn (pow_ne_zero _ hnr))
      rw [neg_one_mul]
      exact (add_eq_zero_iff_neg_eq.mp heq).symm
    apply Nat.even_iff.mp
    by_contra hodd
    have h := congrArg (fun t : F => t ^ g) hvneg
    rw [← pow_mul, pow_mul', hv, one_pow, (Nat.not_even_iff_odd.mp hodd).neg_one_pow] at h
    exact neg_ne_self.mpr one_ne_zero h.symm

end PowerSum
