module

public import PowerShrink
public import PowerPairs
public import PowerAverage
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.GCDMonoid.Finset

@[expose] public section

/-!
# From the common polynomial to recovery

A smallest exponent a and n positive shifts b encode n+1 observations.
First allow arbitrary nonzero weights. In each power class the weighted
contributions must agree. The gcd and weight hypotheses are used only
to turn this statement into a matching of the actual entries.
-/

noncomputable section
namespace PowerSum

variable {ι K F : Type} [Field K] [Field F] [Algebra K F]

open MvPolynomial in
theorem power_injective {x : ι → F} (hx : AlgebraicIndependent K x)
    (k : ℕ) (hk : 0 < k) : Function.Injective (fun i => x i ^ k) := by
  classical
  intro i j hij
  have he : (X i : MvPolynomial ι K) ^ k = X j ^ k := by
    apply hx
    simpa only [map_pow, aeval_X] using hij
  by_contra hne
  have h := congrArg (eval (fun t => if t = i then (1 : K) else 0)) he
  simp [Ne.symm hne, zero_pow hk.ne'] at h

variable [Fintype ι]

theorem sparse_ne_zero {L : Type} [CommRing L] [Nontrivial L] (b : ι → ℕ) (hp : ∀ i, 0 < b i) (c : ι → L) :
    (1 + ∑ j, Polynomial.C (c j) * Polynomial.X ^ b j : Polynomial L) ≠ 0 := by
  intro h
  have h' := congrArg (Polynomial.eval (0 : L)) h
  simp [Polynomial.eval_finsetSum, zero_pow (hp _).ne'] at h'

theorem normal_basis {x : ι → F} (hx : IsTranscendenceBasis K x)
    (b : ι → ℕ) (hp : ∀ i, 0 < b i) (c : ι → F)
    (h : ∀ i, 1 + ∑ j, c j * x i ^ b j = 0) : IsTranscendenceBasis K c := by
  let S := Algebra.adjoin K (Set.range c)
  let d : ι → S := fun i => ⟨c i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  refine transfer_basis hx fun i => ⟨_, sparse_ne_zero b hp d, ?_⟩
  simp only [map_add, map_one, map_sum, map_mul, map_pow, Polynomial.aeval_C,
    Polynomial.aeval_X]
  exact h i

variable [CharZero K] [CharZero F] [IsAlgClosed K] [IsAlgClosed F]

/-- With arbitrary nonzero weights the weighted contributions match
within every class of roots. -/
theorem weighted_match [Nontrivial ι] (a : ℕ) (ha : 0 < a)
    (b : ι → ℕ) (hb : Function.Injective b) (hp : ∀ i, 0 < b i)
    (w : ι → K) (hw : ∀ i, w i ≠ 0)
    (x y : ι → F) (hx : IsTranscendenceBasis K x)
    (he : ∀ l : ℕ, l = a ∨ l ∈ Set.range (fun i => a + b i) →
      (∑ i, algebraMap K F (w i) * x i ^ l) = ∑ i, algebraMap K F (w i) * y i ^ l) :
    ∀ i, ∃ j, same b (x i) (y j) ∧
      algebraMap K F (w i) * x i ^ a = algebraMap K F (w j) * y j ^ a := by
  classical
  obtain ⟨hy, c, hcx, hcy⟩ := common_normal a ha b hb hp w hw x y hx he
  have hc := normal_basis hx b hp c hcx
  let P : Polynomial F := 1 + ∑ j, Polynomial.C (c j) * Polynomial.X ^ b j
  let R := P.roots.toFinset
  have hR (r : F) : r ∈ R ↔ 1 + ∑ j, c j * r ^ b j = 0 := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (sparse_ne_zero b hp c)]
    simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
  refine average_match R a ha b hp ?_ ?_ ?_ w hw x y
    (fun i => (hR _).mpr (hcx i)) (fun i => (hR _).mpr (hcy i))
    (power_injective hx.1) (power_injective hy) (he a (Or.inl rfl))
  · rintro r hr rfl
    simp [hR, zero_pow (hp _).ne'] at hr
  · intro r hr ζ hζ
    simpa only [hR, mul_pow, hζ, one_mul] using (hR r).mp hr
  · intro r hr s hs u hu v hv hrs huv
    obtain ⟨e,her,hes,hec⟩ := pair_transitive b hb hp c hc r s u v
      ((hR _).mp hr) ((hR _).mp hs) ((hR _).mp hu) ((hR _).mp hv)
      (not_forall.mp hrs) (not_forall.mp huv)
    refine ⟨e,her,hes,fun t => ?_⟩
    rw [hR, hR, ← e.injective.eq_iff (a := 1 + ∑ j, c j * t ^ b j)]
    simp only [map_add, map_one, map_sum, map_mul, map_pow, hec, map_zero]

/-- Distinct weights stay distinct under taking a positive integral power.
This holds in particular for any list of positive real weights. -/
def Separated (w : ι → K) : Prop :=
  ∀ (i j : ι) (k : ℕ), 0 < k → w i ^ k = w j ^ k → w i = w j

/-- One minimal set of n+1 exponents. At this stage the gcd can exceed one. -/
theorem match_powers
    (a : ℕ) (ha : 0 < a) (b : ι → ℕ) (hb : Function.Injective b)
    (hp : ∀ i, 0 < b i) (w : ι → K) (hw : ∀ i, w i ≠ 0) (hs : Separated w)
    (x y : ι → F) (hx : AlgebraicIndependent K x)
    (he : ∀ l : ℕ, l = a ∨ l ∈ Set.range (fun i => a + b i) →
      (∑ i, algebraMap K F (w i) * x i ^ l) = ∑ i, algebraMap K F (w i) * y i ^ l) :
    ∀ i, ∃ j, w i = w j ∧ ∀ l : ℕ, l = a ∨ l ∈ Set.range (fun k => a + b k) →
      x i ^ l = y j ^ l := by
  refine shrink_to_basis a ha b hb hp w hw ?_ x y hx he
  intro L _ _ _ _ X Y hX heq i
  have hn : algebraMap K L (w i) ≠ 0 := (map_ne_zero _).mpr (hw i)
  cases subsingleton_or_nontrivial ι with
  | inl h =>
    let : Unique ι := ⟨⟨i⟩, fun _ => h.elim _ _⟩
    refine ⟨i, rfl, fun l hl => ?_⟩
    have h' := heq l hl
    rw [Fintype.sum_unique, Fintype.sum_unique] at h'
    exact mul_left_cancel₀ hn h'
  | inr h =>
    obtain ⟨j, hj, hv⟩ := weighted_match a ha b hb hp w hw X Y hX heq i
    have hwij : w i = w j := by
      apply hs i j (b i) (hp i)
      apply (algebraMap K L).injective
      have h' := congrArg (fun z => z ^ b i) hv
      simp only [mul_pow, ← map_pow, ← pow_mul, mul_comm a (b i)] at h'
      rw [pow_mul, pow_mul, hj i] at h'
      exact mul_right_cancel₀ (pow_ne_zero a (show Y j ^ b i ≠ 0 by
        rw [← hj i]; exact pow_ne_zero _ (hX.1.ne_zero i))) h'
    rw [← hwij] at hv
    have ha' := mul_left_cancel₀ hn hv
    refine ⟨j, hwij, ?_⟩
    rintro l (rfl | ⟨k, rfl⟩)
    · exact ha'
    · rw [pow_add, pow_add, ha', hj k]

end PowerSum
