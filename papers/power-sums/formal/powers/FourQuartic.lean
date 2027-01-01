module

public import PowerMatch

@[expose] public section

noncomputable section
namespace PowerSum

variable {F : Type} [Field F]

open Polynomial in
private theorem quartic_initial (x : Fin 4 → F) :
    let p := ∏ i, (X - C (x i))
    (∑ i, x i ^ 1) = -p.coeff 3 ∧
    (∑ i, x i ^ 2) = (p.coeff 3) ^ 2 - 2 * p.coeff 2 ∧
    (∑ i, x i ^ 3) = -(p.coeff 3) ^ 3 + 3 * p.coeff 3 * p.coeff 2 - 3 * p.coeff 1 := by
  dsimp only
  simp only [Fin.prod_univ_four, Fin.sum_univ_four, coeff_mul_X_sub_C, mul_coeff_zero,
    coeff_sub, coeff_X, coeff_C]
  norm_num
  constructor
  · ring
  constructor <;> ring

open Polynomial in
private theorem quartic_values (b : ℕ) (hb : b = 1 ∨ b = 3) (u v : F) (x : Fin 4 → F)
    (hpoly : (∏ i, (X - C (x i))) = X ^ 4 - C u * X ^ b - C v) :
    ((∑ i, x i ^ 1) = if b = 3 then u else 0) ∧
    ((∑ i, x i ^ 2) = if b = 3 then u ^ 2 else 0) ∧
    ((∑ i, x i ^ 3) = if b = 3 then u ^ 3 else 3 * u) := by
  have h := quartic_initial x
  dsimp only at h
  rw [hpoly] at h
  rcases hb with rfl | rfl
  · simpa [coeff_X_pow] using h
  · simp [coeff_X_pow] at h ⊢
    exact ⟨h.1, h.2.1, h.2.2.trans (by ring)⟩

open Polynomial in
private theorem quartic_rec (b : ℕ) (u v : F) (x : Fin 4 → F)
    (hpoly : (∏ i, (X - C (x i))) = X ^ 4 - C u * X ^ b - C v)
    (n : ℕ) : (∑ i, x i ^ (n + 4)) = u * (∑ i, x i ^ (n + b)) + v * (∑ i, x i ^ n) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := congrArg (Polynomial.eval (x i)) hpoly
  rw [eval_prod, Finset.prod_eq_zero (Finset.mem_univ i) (by simp)] at h
  simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_C] at h
  rw [pow_add, pow_add, sub_eq_iff_eq_add.mp (sub_eq_zero.mp h.symm)]
  ring

open MvPolynomial
variable {K : Type} [Field K] [Algebra K F]

/-- Lift the recurrence to two indeterminates. At (1,1) the values are
natural numbers, so a zero after the initial four terms requires both
predecessors to vanish. -/
private theorem quartic_lift (b : ℕ) (hb : b = 1 ∨ b = 3) (u v : F)
    (x : Fin 4 → F)
    (hpoly : (∏ i, (Polynomial.X - Polynomial.C (x i))) =
      Polynomial.X ^ 4 - Polynomial.C u * Polynomial.X ^ b - Polynomial.C v)
    (n : ℕ) :
    ∃ (p : MvPolynomial (Fin 2) K) (d : ℕ),
      aeval ![u, v] p = ∑ i, x i ^ n ∧ eval (fun _ => 1) p = (d : K) ∧
      (d = 0 → b = 1 ∧ (n = 1 ∨ n = 2 ∨ n = 5)) := by
  obtain ⟨h1, h2, h3⟩ := quartic_values b hb u v x hpoly
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => exact ⟨4, 4, by simp, by simp, by simp⟩
    | 1 =>
      rcases hb with rfl | rfl
      · exact ⟨0, 0, by rw [h1]; simp, by simp, by simp⟩
      · exact ⟨X 0, 1, by rw [h1]; simp, by simp, by simp⟩
    | 2 =>
      rcases hb with rfl | rfl
      · exact ⟨0, 0, by simp [h2], by simp, by simp⟩
      · exact ⟨X 0 ^ 2, 1, by simp [h2], by simp, by simp⟩
    | 3 =>
      rcases hb with rfl | rfl
      · exact ⟨3 * X 0, 3, by simp [h3], by simp, by simp⟩
      · exact ⟨X 0 ^ 3, 1, by simp [h3], by simp, by simp⟩
    | m + 4 =>
      obtain ⟨p, d, hp, hd, hpd⟩ := ih (m + b) (by omega)
      obtain ⟨q, e, hq, he, hqe⟩ := ih m (by omega)
      refine ⟨X 0 * p + X 1 * q, d + e, ?_, ?_, ?_⟩
      · rw [quartic_rec b u v x hpoly m]
        simp [hp, hq]
      · simp [hd, he]
      · intro h
        have hn := hpd (by omega)
        have hm := hqe (by omega)
        omega

variable [CharZero K]

private theorem quartic_zero_index (n b : ℕ) (hb : b = 1 ∨ b = 3)
    (u v : F) (huv : AlgebraicIndependent K ![u, v]) (x : Fin 4 → F)
    (hpoly : (∏ i, (Polynomial.X - Polynomial.C (x i))) =
      Polynomial.X ^ 4 - Polynomial.C u * Polynomial.X ^ b - Polynomial.C v)
    (h : ∑ i, x i ^ n = 0) :
    b = 1 ∧ (n = 1 ∨ n = 2 ∨ n = 5) := by
  obtain ⟨p, d, hp, hd, hz⟩ := quartic_lift (K := K) b hb u v x hpoly n
  have hp0 : p = 0 := algebraicIndependent_iff.mp huv p (hp.trans h)
  rw [hp0, map_zero] at hd
  exact hz (Nat.cast_eq_zero.mp hd.symm)

/-- For the given quartic and independent parameters, the power sums at
two exponents a, a + b can vanish together only at a=1, b=1. -/
theorem quartic_pair (a b : ℕ) (ha : 0 < a) (hb : b = 1 ∨ b = 3)
    (u v : F) (huv : AlgebraicIndependent K ![u, v]) (x : Fin 4 → F)
    (hpoly : (∏ i, (Polynomial.X - Polynomial.C (x i))) =
      Polynomial.X ^ 4 - Polynomial.C u * Polynomial.X ^ b - Polynomial.C v)
    (hs : ∑ i, x i ^ a = 0) (ht : ∑ i, x i ^ (a + b) = 0) :
    a = 1 ∧ b = 1 := by
  have h1 := quartic_zero_index a b hb u v huv x hpoly hs
  have h2 := quartic_zero_index (a + b) b hb u v huv x hpoly ht
  omega

end PowerSum
