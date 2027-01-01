module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Uniform divisor counts for products of bounded polynomial height. -/

public section
open Filter
namespace Sumsets.MulGrid

/-- A prime power costs an extra constant only when the prime is below the cutoff. -/
private theorem prime_power_bound {α C : ℝ} {T p : ℕ} (hα : 0 < α)
    (hT : (2 : ℝ) ^ α⁻¹ < T) (hC : 1 ≤ C) (hC' : 1 ≤ C * (2 ^ α - 1))
    (hp : p.Prime) (k : ℕ) :
    (k : ℝ) + 1 ≤ (if p < T then C else 1) * ((p : ℝ) ^ k) ^ α := by
  rw [← Real.rpow_pow_comm (by positivity)]
  split
  · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have h2 := Real.one_lt_rpow (show (1 : ℝ) < 2 by norm_num) hα
    have hm := Real.rpow_le_rpow (by norm_num) hp2 hα.le
    calc
      (k : ℝ) + 1 ≤ k * (C * (2 ^ α - 1)) + C :=
        add_le_add (le_mul_of_one_le_right (by positivity) hC') hC
      _ = C * (1 + k * (2 ^ α - 1)) := by ring
      _ ≤ C * (2 ^ α) ^ k :=
        mul_le_mul_of_nonneg_left (one_add_mul_sub_le_pow (by linarith) k) (by linarith)
      _ ≤ C * ((p : ℝ) ^ α) ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm k) (by linarith)
  · rename_i ht
    have htp : (T : ℝ) ≤ p := by exact_mod_cast le_of_not_gt ht
    have hm := Real.rpow_le_rpow (by positivity) (hT.le.trans htp) hα.le
    rw [Real.rpow_inv_rpow (by norm_num) hα.ne'] at hm
    rw [one_mul]
    apply le_trans _ (pow_le_pow_left₀ (by norm_num) hm k)
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num, mul_one, add_comm] using
      one_add_mul_sub_le_pow (show (-1 : ℝ) ≤ 2 by norm_num) k

private theorem prod_nat_rpow (s : Finset ℕ) (f : ℕ → ℕ) (α : ℝ) :
    (∏ p ∈ s, (f p : ℝ) ^ α) = ((∏ p ∈ s, f p : ℕ) : ℝ) ^ α := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.cast_mul,
      Real.mul_rpow (by positivity) (by positivity), ih]

private theorem divisors_bound {α : ℝ} (hα : 0 < α) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, 0 < n → (n.divisors.card : ℝ) ≤ A * (n : ℝ) ^ α := by
  obtain ⟨T, hT⟩ := exists_nat_gt ((2 : ℝ) ^ α⁻¹)
  let C := max 1 ((2 : ℝ) ^ α - 1)⁻¹
  have hC : 1 ≤ C := le_max_left _ _
  have h2 := Real.one_lt_rpow (show (1 : ℝ) < 2 by norm_num) hα
  have hC' : 1 ≤ C * (2 ^ α - 1) := by
    rw [← div_le_iff₀ (sub_pos.mpr h2), one_div]
    exact le_max_right _ _
  refine ⟨C ^ T, pow_nonneg (zero_le_one.trans hC) _, ?_⟩
  intro n hn
  have hcard : (n.primeFactors.filter (· < T)).card ≤ T := by
    refine le_trans ?_ (Finset.card_range T).le
    exact Finset.card_le_card fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
  rw [Nat.card_divisors hn.ne', Nat.cast_prod]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, (if p < T then C else 1) *
          ((p ^ n.factorization p : ℕ) : ℝ) ^ α := by
      apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
      intro p hp
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow]
      exact prime_power_bound hα hT hC hC' (Nat.prime_of_mem_primeFactors hp) _
    _ = C ^ (n.primeFactors.filter (· < T)).card * (n : ℝ) ^ α := by
      rw [Finset.prod_mul_distrib, ← Finset.prod_filter (· < T) (fun _ => C),
        Finset.prod_const, prod_nat_rpow, ← Nat.prod_primeFactors_pow_factorization hn.ne']
    _ ≤ C ^ T * (n : ℝ) ^ α :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC hcard) (by positivity)

/-- For fixed positive exponents the scale threshold is uniform over all
positive integers up to the indicated height. -/
theorem divisors_eventually {M e : ℝ} (hM : 0 < M) (he : 0 < e) :
    ∀ᶠ P : ℝ in atTop, ∀ n : ℕ, 0 < n → (n : ℝ) ≤ P ^ M → (n.divisors.card : ℝ) ≤ P ^ e := by
  have hα : 0 < e / 2 / M := by positivity
  obtain ⟨A, hA, h⟩ := divisors_bound hα
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_atTop (half_pos he)).eventually (eventually_ge_atTop A)] with P hP hPA
  intro n hn hnP
  calc
    _ ≤ A * (n : ℝ) ^ (e / 2 / M) := h n hn
    _ ≤ P ^ (e / 2) * (P ^ M) ^ (e / 2 / M) :=
      mul_le_mul hPA (Real.rpow_le_rpow (by positivity) hnP hα.le) (by positivity) (by positivity)
    _ = P ^ e := by
      rw [← Real.rpow_mul hP.le, mul_div_cancel₀ _ hM.ne', ← Real.rpow_add hP, add_halves]

end Sumsets.MulGrid
