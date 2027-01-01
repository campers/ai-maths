module

public import PowerMatch
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Four nodes with three vanishing power sums

Pick two independent coordinates as the first list. The other two,
with opposite weights, must have the same measurements. If pairing
is impossible then the four coordinates exhaust a generic trinomial.
-/

namespace PowerSum
variable {K F : Type} [Field K] [Field F] [Algebra K F]

private theorem trinomial_basis {x : Fin 2 → F} (hx : IsTranscendenceBasis K x)
    (b c : ℕ) (hbc : b < c) (u v : F)
    (h : ∀ i, x i ^ c - u * x i ^ b - v = 0) :
    AlgebraicIndependent K ![u, v] := by
  let S := Algebra.adjoin K (Set.range ![u, v])
  let U : S := ⟨u, Algebra.subset_adjoin ⟨0, rfl⟩⟩
  let V : S := ⟨v, Algebra.subset_adjoin ⟨1, rfl⟩⟩
  let P : Polynomial S := Polynomial.X ^ c - Polynomial.C U * Polynomial.X ^ b -
    Polynomial.C V
  have hP : P ≠ 0 := by
    intro he
    have hz := congrArg (fun f : Polynomial S => f.coeff c) he
    simp [P, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_C, hbc.ne', Nat.ne_of_gt (Nat.zero_le b |>.trans_lt hbc)] at hz
  have hi : IsTranscendenceBasis K ![u, v] := by
    refine transfer_basis hx fun i => ⟨P, hP, ?_⟩
    simp only [P, map_sub, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    exact h i
  exact hi.1

private theorem combine_four (x y : Fin 2 → F) (hx : Function.Injective x)
    (hy : Function.Injective y) (hd : ∀ i j, x i ≠ y j) :
    ∃ z : Fin 4 → F, Function.Injective z ∧
      (∀ t, (∃ i, x i = t) ∨ (∃ i, y i = t) ↔ ∃ i, z i = t) ∧
      ∀ k : ℕ, (∑ i, z i ^ k) = (∑ i, x i ^ k) + ∑ i, y i ^ k := by
  let z : Fin 4 → F := ![x 0, x 1, y 0, y 1]
  refine ⟨z, ?_, ?_, ?_⟩
  · have hx' := hx.ne (show (0 : Fin 2) ≠ 1 by decide)
    have hy' := hy.ne (show (0 : Fin 2) ≠ 1 by decide)
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [z, hx', hx'.symm, hy', hy'.symm, hd, fun j i => (hd i j).symm]
  · intro t
    simp only [Fin.exists_fin_succ, Fin.exists_fin_zero, or_false, z]
    simp [or_assoc]
  · intro k
    simp [Fin.sum_univ_four, Fin.sum_univ_two, z, add_assoc]

variable [CharZero K] [CharZero F] [IsAlgClosed K] [IsAlgClosed F]

theorem four_trinomial (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hbc : b < c)
    (hg : Nat.gcd a (Nat.gcd b c) = 1) (x y : Fin 2 → F) (hx : IsTranscendenceBasis K x)
    (he : ∀ k : ℕ, k = a ∨ k = a+b ∨ k = a+c →
      (∑ i, x i ^ k) + (∑ i, y i ^ k) = 0) :
    (Nat.gcd b c % 2 = 0) ∨ (Nat.gcd b c = 1 ∧
      ∃ (u v : F) (z : Fin 4 → F), AlgebraicIndependent K ![u,v] ∧
        Function.Injective z ∧ (∀ t : F, t^c-u*t^b-v=0 ↔ ∃ i, z i=t) ∧
        (∑ i, z i ^ a) = 0 ∧ (∑ i, z i ^ (a+b)) = 0) := by
  classical
  let s : Fin 2 → ℕ := ![b,c]
  have hs : Function.Injective s := StrictMono.injective
    (Fin.strictMono_iff_lt_succ.mpr fun i => by fin_cases i; exact hbc)
  have hp (i : Fin 2) : 0 < s i := by fin_cases i; exact hb; exact hb.trans hbc
  obtain ⟨hy, d, hdx, hdy⟩ := pair_common_normal a ha s hs hp
    (fun _ => (1 : K)) (fun _ => one_ne_zero) (fun _ => -1) (fun _ => neg_ne_zero.mpr one_ne_zero)
    x y hx (by
      intro k hk
      simp only [map_one, map_neg, one_mul, neg_mul, Finset.sum_neg_distrib]
      apply eq_neg_of_add_eq_zero_left
      apply he
      rcases hk with h | ⟨i, rfl⟩
      · exact .inl h
      · fin_cases i
        · exact .inr (.inl rfl)
        · exact .inr (.inr rfl))
  have hd := normal_basis hx s hp d hdx
  let P : Polynomial F := 1 + ∑ j, Polynomial.C (d j) * Polynomial.X ^ s j
  let R := P.roots.toFinset
  have hR (r : F) : r ∈ R ↔ 1 + ∑ j, d j * r ^ s j = 0 := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (sparse_ne_zero s hp d)]
    simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
  have hxR (i : Fin 2) := (hR _).mpr (hdx i)
  have hyR (i : Fin 2) := (hR _).mpr (hdy i)
  have hf := four_average (K := K) R a ha s hp hg (by
    rintro r hr rfl
    simp [hR, zero_pow (hp _).ne'] at hr) (by
    intro r hr ζ hζ
    simpa only [hR, mul_pow, hζ, one_mul] using (hR r).mp hr) (by
    intro r hr t ht u hu v hv hrt huv
    obtain ⟨e,her,het,hed⟩ := pair_transitive s hs hp d hd r t u v
      ((hR _).mp hr) ((hR _).mp ht) ((hR _).mp hu) ((hR _).mp hv)
      (not_forall.mp hrt) (not_forall.mp huv)
    refine ⟨e,her,het,fun z => ?_⟩
    rw [hR, hR, ← e.injective.eq_iff (a := 1 + ∑ j, d j * z ^ s j)]
    simp only [map_add, map_one, map_sum, map_mul, map_pow, hed, map_zero])
    x y hxR hyR (power_injective hx.1) (power_injective hy) (he a (.inl rfl))
  rcases hf with heven | ⟨hg1,_,hc,hdj⟩
  · exact .inl heven
  let u := -(d 0) / d 1
  let v := -1 / d 1
  have hm (t : F) : t^c-u*t^b-v=0 ↔ t ∈ R := by
    have h1 := hd.1.ne_zero 1
    rw [hR, Fin.sum_univ_two]
    change t^c-u*t^b-v=0 ↔ 1 + (d 0 * t^b + d 1 * t^c) = 0
    rw [← mul_eq_zero_iff_right h1]
    unfold u v
    field_simp
    ring_nf
  obtain ⟨z,hz,hzz,hpow⟩ := combine_four x y hx.1.injective hy.injective hdj
  refine .inr ⟨hg1,u,v,z,trinomial_basis hx b c hbc u v (fun i => (hm _).mpr (hxR i)),
    hz, fun t => ?_, ?_, ?_⟩
  · rw [hm, ← hzz]
    exact ⟨hc t, by rintro (⟨i, rfl⟩ | ⟨i, rfl⟩); exact hxR i; exact hyR i⟩
  · rw [hpow, he a (.inl rfl)]
  · rw [hpow, he (a+b) (.inr (.inl rfl))]

end PowerSum
