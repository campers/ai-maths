module

public import PowerMatch

@[expose] public section

noncomputable section
namespace PowerSum

variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero K]

/-- Eliminating the putative repeated root produces a nonzero relation
between the two independent coefficients. -/
private theorem sparse_simple (b c : ℕ) (hb : 0 < b) (hc : b < c)
    (u v : F) (huv : AlgebraicIndependent K ![u, v]) (t : F)
    (ht : t ^ c - u * t ^ b - v = 0)
    (hd : (c : F) * t ^ (c - 1) - u * ((b : F) * t ^ (b - 1)) = 0) : False := by
  have ht0 : t ≠ 0 := by
    intro h
    subst t
    have hv : v ≠ 0 := huv.ne_zero 1
    simp [zero_pow hb.ne', zero_pow (hb.trans hc).ne', hv] at ht
  have he : (c : F) * t ^ c = (b : F) * u * t ^ b := by
    rw [show t ^ c = t ^ (c - 1) * t by rw [← pow_succ, Nat.sub_add_cancel (hb.trans hc)],
      show t ^ b = t ^ (b - 1) * t by rw [← pow_succ, Nat.sub_add_cancel hb]]
    linear_combination t * hd
  have h1 : (c : F) * t ^ (c - b) = (b : F) * u := by
    apply mul_right_cancel₀ (pow_ne_zero b ht0)
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hc.le]
    exact he
  have h2 : (c : F) * v = ((b : F) - c) * u * t ^ b := by
    linear_combination he - (c : F) * ht
  have hz : ((c : F) * v) ^ (c - b) * (c : F) ^ b =
      (((b : F) - c) * u) ^ (c - b) * ((b : F) * u) ^ b := by
    rw [h2, ← h1, mul_pow (((b : F) - c) * u), mul_pow (c : F),
      ← pow_mul, ← pow_mul, mul_comm b (c - b)]
    ring
  let b' := (b : MvPolynomial (Fin 2) K)
  let c' := (c : MvPolynomial (Fin 2) K)
  let P := (c' * MvPolynomial.X 1) ^ (c - b) * c' ^ b -
    ((b' - c') * MvPolynomial.X 0) ^ (c - b) * (b' * MvPolynomial.X 0) ^ b
  have hp : P = 0 := algebraicIndependent_iff.mp huv _ (by simp [P, b', c', hz])
  have h := congrArg (MvPolynomial.eval ![(0 : K), 1]) hp
  have hc0 : (c : K) ≠ 0 := Nat.cast_ne_zero.mpr (hb.trans hc).ne'
  simp [P, b', c', zero_pow (Nat.sub_pos_of_lt hc).ne', hc0] at h

open Polynomial

/-- Four distinct roots exhausting the sparse polynomial give its full
factorization, since algebraic independence excludes multiple roots. -/
theorem sparse_split [IsAlgClosed F] (b c : ℕ) (hb : 0 < b) (hc : b < c)
    (u v : F) (huv : AlgebraicIndependent K ![u, v])
    (x : Fin 4 → F) (hx : Function.Injective x)
    (hr : ∀ t : F, t ^ c - u * t ^ b - v = 0 ↔ ∃ i, x i = t) :
    c = 4 ∧ (∏ i, (X - C (x i))) = X ^ 4 - C u * X ^ b - C v := by
  classical
  let p := X ^ c - C u * X ^ b - C v
  have hm : p.Monic := by
    unfold p
    rw [sub_sub]
    apply monic_X_pow_sub
    exact (degree_add_le _ _).trans_lt (max_lt
      ((degree_C_mul_X_pow_le b u).trans_lt (by exact_mod_cast hc))
      (degree_C_le.trans_lt (by exact_mod_cast hb.trans hc)))
  have hdeg : p.natDegree = c := by
    unfold p
    rw [natDegree_sub_C, natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
    rw [natDegree_X_pow]
    exact (natDegree_C_mul_X_pow_le u b).trans_lt hc
  have hs : p.Splits := IsAlgClosed.splits p
  have hn : p.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro t
    rw [count_roots]
    by_contra! h
    obtain ⟨ht, hd⟩ := (one_lt_rootMultiplicity_iff_isRoot hm.ne_zero).mp h
    simp only [IsRoot.def, p, derivative_sub, derivative_X_pow, derivative_C_mul,
      derivative_C, sub_zero, eval_sub, eval_mul, eval_pow, eval_X, eval_C] at ht hd
    exact sparse_simple b c hb hc u v huv t ht hd
  have hroots : p.roots = Finset.univ.val.map x := by
    refine (hn.ext (Finset.univ.nodup.map hx)).mpr fun t => ?_
    rw [mem_roots hm.ne_zero, IsRoot.def]
    simp only [p, eval_sub, eval_mul, eval_pow, eval_X, eval_C, hr,
      Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and]
  have hc4 : c = 4 := by
    rw [← hdeg, hs.natDegree_eq_card_roots, hroots, Multiset.card_map,
      ← Finset.card_def, Finset.card_univ, Fintype.card_fin]
  refine ⟨hc4, ?_⟩
  have hp : p = X ^ 4 - C u * X ^ b - C v := by unfold p; rw [hc4]
  rw [← hp, hs.eq_prod_roots_of_monic hm, hroots, Multiset.map_map]
  rfl

end PowerSum
