module

public import SieveSquare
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

/-- Mass on the multiples of d in an arbitrary finite set. -/
def mass (A : Finset ℕ) (f : ℕ → ℝ) (d : ℕ) :=
  ∑ n ∈ A, if d ∣ n then f n else 0

/-- Primes that cost at least one unit of the given majorant. -/
def counted (A : Finset ℕ) (T : ℕ) (f : ℕ → ℝ) : Finset ℕ :=
  A.filter (fun p => p.Prime ∧ T < p ∧ 1 ≤ f p)

def score (T n : ℕ) := ∑ i ∈ Icc 1 T, if i ∣ n then weight T i else 0

def upper (A : Finset ℕ) (T : ℕ) (f : ℕ → ℝ) :=
  ∑ n ∈ A, f n * (score T n)^2

theorem score_prime {T p : ℕ} (hT : 1 ≤ T) (hp : Nat.Prime p) (h : T < p) :
    score T p = D T := by
  rw [score, sum_eq_single_of_mem 1 (mem_Icc.mpr ⟨le_rfl, hT⟩)]
  · simp [weight_one]
  · intro i hi hn
    refine ite_eq_right fun hdiv => ?_
    have he := (hp.eq_one_or_self_of_dvd i hdiv).resolve_left hn
    exact (ne_of_lt ((mem_Icc.mp hi).2.trans_lt h)) he

theorem lower_bound {A : Finset ℕ} {T : ℕ} {f : ℕ → ℝ} (hT : 1 ≤ T)
    (hf : ∀ n ∈ A, 0 ≤ f n) :
    ((counted A T f).card : ℝ) * (H T / 2)^2 ≤ upper A T f := by
  have hp := H_pos hT
  have hD : H T / 2 ≤ D T := by linarith [H_le_two_D hT]
  calc
    _ = ∑ _n ∈ counted A T f, (H T / 2)^2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ counted A T f, f n * (score T n)^2 := by
      apply sum_le_sum
      intro n hn
      obtain ⟨_, hprime, ht, hv⟩ := mem_filter.mp hn
      rw [score_prime hT hprime ht]
      exact (pow_le_pow_left₀ (by positivity) hD 2).trans
        (le_mul_of_one_le_left (sq_nonneg _) hv)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun n hn _ => mul_nonneg (hf n hn) (sq_nonneg _)

theorem expand (A : Finset ℕ) (T : ℕ) (f : ℕ → ℝ) :
    upper A T f =
      ∑ i ∈ Icc 1 T, ∑ j ∈ Icc 1 T, weight T i * weight T j * mass A f (Nat.lcm i j) := by
  unfold upper mass score
  simp only [sq, sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro n _
  by_cases hi : i ∣ n <;> by_cases hj : j ∣ n <;>
    simp [Nat.lcm_dvd_iff, hi, hj]
  ring

theorem signed_entry {w v m X Y : ℝ} (h : |m - X| ≤ Y) :
    w * v * m ≤ w * v * X + |w| * |v| * Y := by
  have h' : w * v * (m-X) ≤ |w| * |v| * Y := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  linarith

theorem upper_bound {A : Finset ℕ} {T : ℕ} {f : ℕ → ℝ} {X E : ℝ}
    (hT : 1 ≤ T) (hx : 0 ≤ X) (he : 0 ≤ E)
    (hm : ∀ d ∈ Icc 1 (T^2), |mass A f d - X / d| ≤ E / d) :
    upper A T f ≤ X * H T + E * (H T)^5 := by
  rw [expand]
  calc
    _ ≤ X * energy T (weight T) + E * energy T (fun i => |weight T i|) := by
      unfold energy
      simp only [mul_sum, ← sum_add_distrib]
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      have hl : Nat.lcm i j ∈ Icc 1 (T^2) := by
        obtain ⟨hi0, hiT⟩ := mem_Icc.mp hi
        obtain ⟨hj0, hjT⟩ := mem_Icc.mp hj
        rw [mem_Icc, sq]
        exact ⟨Nat.lcm_pos hi0 hj0, (Nat.lcm_le_mul hi0 hj0).trans (Nat.mul_le_mul hiT hjT)⟩
      exact (signed_entry (w := weight T i) (v := weight T j) (hm _ hl)).trans
        (by apply le_of_eq; ring)
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (energy_weight T) hx)
      (mul_le_mul_of_nonneg_left (energy_abs T hT) he)

/-- A finite upper bound with a remainder proportional to the inverse modulus.
No hypothesis on the distribution of the primes is needed. -/
theorem sieve_count {A : Finset ℕ} {T : ℕ} {f : ℕ → ℝ} {X E : ℝ}
    (hT : 1 ≤ T) (hf : ∀ n ∈ A, 0 ≤ f n) (hx : 0 ≤ X) (he : 0 ≤ E)
    (hm : ∀ d ∈ Icc 1 (T^2), |mass A f d - X / d| ≤ E / d) :
    ((counted A T f).card : ℝ) ≤ 4 * (X / H T + E * (H T)^3) := by
  have hp := H_pos hT
  apply le_of_mul_le_mul_right _ (show 0 < (H T / 2)^2 by positivity)
  exact ((lower_bound hT hf).trans (upper_bound hT hx he hm)).trans
    (by apply le_of_eq; field_simp; ring)

end MaxOrder.Sieve
