module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Data.Nat.Totient
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section
namespace MaxOrder.Sieve
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-!
## A finite square sieve with harmonic normalization

For the comparison of maximal orders a fixed factor in the main term is harmless.
Use the signed diagonal entries μ(r)/r instead of optimizing a quadratic form.
All sums use a finite interval of positive integers, including nonsquarefree ones.
-/

/-- Harmonic sum through the cutoff. -/
def H (T : ℕ) : ℝ := ∑ i ∈ Icc 1 T, 1 / (i : ℝ)

/-- Signed diagonal entries of the square sieve. -/
def diag (r : ℕ) : ℝ := (μ r : ℝ) / r

/-- The squarefree harmonic sum. -/
def D (T : ℕ) : ℝ := ∑ i ∈ Icc 1 T, (μ i : ℝ) ^ 2 / i

theorem mu_bound (i : ℕ) : |(μ i : ℝ)| ≤ 1 := by
  exact_mod_cast (abs_moebius_le_one (n := i))

theorem H_pos {T : ℕ} (hT : 1 ≤ T) : 0 < H T := by
  apply Finset.sum_pos
  · intro n hn
    have hn' : 0 < n := (mem_Icc.mp hn).1
    positivity
  · exact ⟨1, mem_Icc.mpr ⟨le_rfl, hT⟩⟩

theorem inv_sq_sum {T : ℕ} (hT : 1 ≤ T) :
    (∑ i ∈ Icc 1 T, 1 / (i : ℝ)^2) ≤ 2 := by
  let f := fun i : ℕ => -2 / (i : ℝ)
  calc
    _ ≤ ∑ i ∈ Icc 1 T, (f (i+1) - f i) := by
      apply sum_le_sum
      intro n hn
      have h : (1 : ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
      have hp : 0 < (n : ℝ) := by linarith
      dsimp [f]
      rw [Nat.cast_add, Nat.cast_one]
      field_simp
      linarith
    _ ≤ 2 := by
      rw [sum_Icc_sub hT]
      have hh : f (T+1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
      have ho : f 1 = -2 := by norm_num [f]
      linarith

theorem H_le_two_D {T : ℕ} (hT : 1 ≤ T) : H T ≤ 2 * D T := by
  let mass (a d : ℕ) := (1 / (a : ℝ)^2) * ((μ d : ℝ)^2 / d)
  let pieces (n a d : ℕ) := if n = a^2 * d then mass a d else 0
  have hp (n a d : ℕ) : 0 ≤ pieces n a d := by
    unfold pieces mass
    split <;> positivity
  have hD : 0 ≤ D T := sum_nonneg fun _ _ => by positivity
  calc
    _ ≤ ∑ n ∈ Icc 1 T, ∑ a ∈ Icc 1 T, ∑ d ∈ Icc 1 T, pieces n a d := by
      apply sum_le_sum
      intro n hn
      obtain ⟨a, d, had, hd⟩ := exists_sq_mul_squarefree n
      obtain ⟨hn1, hnT⟩ := mem_Icc.mp hn
      have ha : a ∈ Icc 1 T := by
        have hdiv : a ∣ n := ⟨a*d, by rw [← had, sq, mul_assoc]⟩
        have ha0 : a ≠ 0 := by rintro rfl; simp at had; omega
        exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero ha0, (Nat.le_of_dvd hn1 hdiv).trans hnT⟩
      have hdT : d ∈ Icc 1 T := by
        have hdiv : d ∣ n := ⟨a^2, by rw [← had, mul_comm]⟩
        exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero hd.ne_zero, (Nat.le_of_dvd hn1 hdiv).trans hnT⟩
      have hsq : (μ d : ℝ)^2 = 1 := by exact_mod_cast moebius_sq_eq_one_of_squarefree hd
      calc
        _ = pieces n a d := by
          simp only [pieces, ite_eq_left had.symm, mass, hsq]
          rw [← had, Nat.cast_mul, Nat.cast_pow, div_mul_div_comm, one_mul]
        _ ≤ ∑ d ∈ Icc 1 T, pieces n a d :=
          single_le_sum (f := pieces n a) (fun _ _ => hp _ _ _) hdT
        _ ≤ _ := single_le_sum (f := fun a => ∑ d ∈ Icc 1 T, pieces n a d)
          (fun _ _ => sum_nonneg fun _ _ => hp _ _ _) ha
    _ ≤ ∑ a ∈ Icc 1 T, ∑ d ∈ Icc 1 T, mass a d := by
      rw [sum_comm]
      apply sum_le_sum
      intro a _
      rw [sum_comm]
      apply sum_le_sum
      intro d _
      simp only [pieces, sum_ite_eq']
      split
      · exact le_rfl
      · unfold mass
        positivity
    _ = (∑ a ∈ Icc 1 T, 1 / (a : ℝ)^2) * D T := by
      rw [Finset.sum_mul]
      simp only [mass, D, Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_right (inv_sq_sum hT) hD

/-- An upper divisor transform, summing along multiples within the cutoff. -/
def multiples (T : ℕ) (f : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ i ∈ Icc 1 T, if d ∣ i then f i else 0

/-- Inverse upper divisor transform on the same interval. -/
def undo (T : ℕ) (f : ℕ → ℝ) (i : ℕ) : ℝ :=
  multiples T (fun r => (μ (r / i) : ℝ) * f r) i

theorem mu_sum_quotient (n : ℕ) :
    (∑ j ∈ n.divisors, (μ (n / j) : ℝ)) = if n = 1 then 1 else 0 := by
  rw [Nat.sum_div_divisors n (fun i => (μ i : ℝ))]
  have hz := coe_zeta_mul_apply (f := μ) (x := n)
  rw [mul_comm, moebius_mul_coe_zeta, ArithmeticFunction.one_apply] at hz
  rw [← Int.cast_sum, ← hz]
  simp only [apply_ite Int.cast, Int.cast_one, Int.cast_zero]

theorem mu_interval {T d r : ℕ} (hd : d ∈ Icc 1 T) (hr : r ∈ Icc 1 T) :
    (∑ i ∈ Icc 1 T, if d ∣ i ∧ i ∣ r then (μ (r / i) : ℝ) else 0)
      = if r = d then 1 else 0 := by
  have hd0 : 0 < d := (mem_Icc.mp hd).1
  have hr0 : 0 < r := (mem_Icc.mp hr).1
  by_cases h : d ∣ r
  · have hr' := Nat.div_pos (Nat.le_of_dvd hr0 h) hd0
    have he : r / d = 1 ↔ r = d := by rw [Nat.div_eq_iff_eq_mul_left hd0 h, one_mul]
    simp only [← sum_filter, ← he]
    rw [← mu_sum_quotient]
    symm
    apply sum_bij (fun j _ => d*j)
    · intro j hj
      have hdj := (Nat.dvd_div_iff_mul_dvd h).mp (Nat.dvd_of_mem_divisors hj)
      have hj0 := Nat.pos_of_mem_divisors hj
      exact mem_filter.mpr ⟨mem_Icc.mpr
        ⟨Nat.mul_pos hd0 hj0, (Nat.le_of_dvd hr0 hdj).trans (mem_Icc.mp hr).2⟩,
        dvd_mul_right _ _, hdj⟩
    · intro i _ j _ heq
      exact Nat.eq_of_mul_eq_mul_left hd0 heq
    · intro i hi
      obtain ⟨_, ⟨⟨k, rfl⟩, hk⟩⟩ := mem_filter.mp hi
      exact ⟨k, Nat.mem_divisors.mpr ⟨(Nat.dvd_div_iff_mul_dvd h).mpr hk,
        hr'.ne'⟩, rfl⟩
    · intro j _
      rw [Nat.div_div_eq_div_mul]
  · have hne : r ≠ d := by rintro rfl; exact h dvd_rfl
    rw [ite_eq_right hne]
    apply sum_eq_zero
    intro i _
    exact ite_eq_right fun hh => h (dvd_trans hh.1 hh.2)

theorem multiples_undo (T : ℕ) (f : ℕ → ℝ) {d : ℕ} (hd : d ∈ Icc 1 T) :
    multiples T (undo T f) d = f d := by
  calc
    _ = ∑ i ∈ Icc 1 T, ∑ r ∈ Icc 1 T,
        (if d ∣ i ∧ i ∣ r then (μ (r / i) : ℝ) else 0) * f r := by
      apply sum_congr rfl
      intro i _
      by_cases h : d ∣ i <;> simp [undo, multiples, h, ite_mul]
    _ = ∑ r ∈ Icc 1 T,
        (∑ i ∈ Icc 1 T, if d ∣ i ∧ i ∣ r then (μ (r / i) : ℝ) else 0) * f r := by
      rw [sum_comm]
      simp only [sum_mul]
    _ = ∑ r ∈ Icc 1 T, if r = d then f r else 0 := by
      apply sum_congr rfl
      intro r hr
      rw [mu_interval hd hr, ite_mul, one_mul, zero_mul]
    _ = _ := by rw [sum_ite_eq', ite_eq_left hd]

theorem H_mono {U T : ℕ} (hle : U ≤ T) : H U ≤ H T := by
  apply sum_le_sum_of_subset_of_nonneg
  · exact Finset.Icc_subset_Icc le_rfl hle
  · intro i _ _
    positivity

theorem multiples_harmonic {T d : ℕ} (hd : 0 < d) :
    multiples T (fun i => 1 / (i : ℝ)) d ≤ H T / d := by
  unfold multiples
  rw [← sum_filter]
  calc
    _ = ∑ j ∈ Icc 1 (T / d), 1 / ((d : ℝ) * j) := by
      symm
      apply sum_bij (fun j _ => d*j)
      · intro j hj
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd (mem_Icc.mp hj).1,
          by rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp (mem_Icc.mp hj).2⟩,
          dvd_mul_right _ _⟩
      · intro i _ j _ he
        exact Nat.eq_of_mul_eq_mul_left hd he
      · intro i hi
        obtain ⟨hi, k, rfl⟩ := mem_filter.mp hi
        refine ⟨k, mem_Icc.mpr ⟨?_, (Nat.le_div_iff_mul_le hd).mpr ?_⟩, rfl⟩
        · have := (mem_Icc.mp hi).1
          exact Nat.pos_of_mul_pos_left this
        · rw [Nat.mul_comm]
          exact (mem_Icc.mp hi).2
      · intro j _
        rw [Nat.cast_mul]
    _ = H (T / d) / d := by
      unfold H
      rw [div_eq_mul_inv, sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ _ := div_le_div_of_nonneg_right (H_mono (Nat.div_le_self _ _)) (by positivity)

/-- Unnormalized weights. Their first value is D and they never exceed H in modulus. -/
def weight (T i : ℕ) : ℝ := (i : ℝ) * undo T diag i

theorem weight_one (T : ℕ) : weight T 1 = D T := by
  simp only [weight, undo, diag, multiples, D, Nat.cast_one, one_mul, one_dvd,
    ↓reduceIte, Nat.div_one, ← mul_div_assoc, sq]

theorem weight_bound {T i : ℕ} (hi : 0 < i) : |weight T i| ≤ H T := by
  unfold weight undo multiples
  rw [abs_mul, abs_of_pos (Nat.cast_pos.mpr hi : (0:ℝ) < i)]
  calc
    _ ≤ (i : ℝ) * multiples T (fun r => 1 / (r : ℝ)) i := by
      gcongr
      refine (abs_sum_le_sum_abs _ _).trans ?_
      apply sum_le_sum
      intro r hr
      by_cases h : i ∣ r
      · simp only [ite_eq_left h, diag, abs_mul, abs_div, Nat.abs_cast]
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right
          ((mul_le_mul (mu_bound _) (mu_bound _) (abs_nonneg _) zero_le_one).trans
            (by rw [one_mul])) (by positivity)
      · simp [h]
    _ ≤ (i : ℝ) * (H T / i) :=
      mul_le_mul_of_nonneg_left (multiples_harmonic hi) (by positivity)
    _ = _ := by field_simp

theorem weight_diagonal (T : ℕ) {r : ℕ} (hr : r ∈ Icc 1 T) :
    multiples T (fun i => weight T i / i) r = diag r := by
  rw [← multiples_undo T diag hr]
  apply sum_congr rfl
  intro i hi
  have hi0 : 0 < i := (mem_Icc.mp hi).1
  by_cases h : r ∣ i
  · simp only [ite_eq_left h, weight]
    field_simp
  · simp [h]

end MaxOrder.Sieve
