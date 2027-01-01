module

public import SieveWeights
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

/-- Main term after expanding the divisor square. -/
def energy (T : ℕ) (w : ℕ → ℝ) :=
  ∑ i ∈ Icc 1 T, ∑ j ∈ Icc 1 T, w i * w j / (Nat.lcm i j : ℝ)

theorem totient_common {T i j : ℕ} (hi : i ∈ Icc 1 T) (hj : j ∈ Icc 1 T) :
    (∑ r ∈ Icc 1 T, if r ∣ i ∧ r ∣ j then (Nat.totient r : ℝ) else 0) =
    (Nat.gcd i j : ℝ) := by
  have hi0 : 0 < i := (mem_Icc.mp hi).1
  have hg : 0 < Nat.gcd i j := Nat.gcd_pos_of_pos_left j hi0
  have hset : (Icc 1 T).filter (fun r => r ∣ i ∧ r ∣ j) = (Nat.gcd i j).divisors := by
    ext r
    rw [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    exact ⟨fun h => ⟨h.2, hg.ne'⟩, fun h =>
      ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos h.1.1 hi0,
        (Nat.le_of_dvd (mem_Icc.mp hj).1 h.1.2).trans (mem_Icc.mp hj).2⟩, h.1⟩⟩
  rw [← sum_filter, hset]
  exact_mod_cast Nat.sum_totient _

theorem energy_entry {T i j : ℕ} (hi : i ∈ Icc 1 T) (hj : j ∈ Icc 1 T)
    (w : ℕ → ℝ) :
    w i * w j / (Nat.lcm i j : ℝ) =
    ∑ r ∈ Icc 1 T, (Nat.totient r : ℝ) *
      ((if r ∣ i then w i / (i : ℝ) else 0) * (if r ∣ j then w j / (j : ℝ) else 0)) := by
  have hi0 : 0 < i := (mem_Icc.mp hi).1
  have hj0 : 0 < j := (mem_Icc.mp hj).1
  have hl := Nat.lcm_pos hi0 hj0
  have hg : (Nat.gcd i j : ℝ) * Nat.lcm i j = (i : ℝ) * j := by
    exact_mod_cast Nat.gcd_mul_lcm i j
  calc
    _ = (Nat.gcd i j : ℝ) * ((w i / i) * (w j / j)) := by
      field_simp
      linear_combination -w i * w j * hg
    _ = _ := by
      rw [← totient_common hi hj, sum_mul]
      apply sum_congr rfl
      intro r _
      by_cases hi' : r ∣ i <;> by_cases hj' : r ∣ j <;> simp [hi', hj']

theorem energy_identity (T : ℕ) (w : ℕ → ℝ) :
    energy T w = ∑ r ∈ Icc 1 T, (Nat.totient r : ℝ) *
      (multiples T (fun i => w i / i) r)^2 := by
  unfold energy
  calc
    _ = ∑ i ∈ Icc 1 T, ∑ j ∈ Icc 1 T, ∑ r ∈ Icc 1 T, (Nat.totient r : ℝ) *
        ((if r ∣ i then w i / i else 0) * (if r ∣ j then w j / j else 0)) := by
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      exact energy_entry hi hj w
    _ = _ := by
      rw [sum_comm]
      unfold multiples
      simp only [sq, Finset.mul_sum]
      conv_rhs => rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      simp only [Finset.mul_sum, mul_comm]
theorem energy_weight (T : ℕ) : energy T (weight T) ≤ H T := by
  rw [energy_identity]
  apply sum_le_sum
  intro r hr
  rw [weight_diagonal T hr]
  have hr0 : 0 < r := (mem_Icc.mp hr).1
  have hφ : (Nat.totient r : ℝ) ≤ r := by exact_mod_cast Nat.totient_le r
  have hμ : (μ r : ℝ) ^ 2 ≤ 1 := by
    rw [← sq_abs]
    simpa using pow_le_pow_left₀ (abs_nonneg _) (mu_bound r) 2
  unfold diag
  rw [div_pow]
  calc
    _ ≤ (r : ℝ) * (1 / (r : ℝ)^2) := by gcongr
    _ = _ := by field_simp

theorem energy_unit (T : ℕ) (hT : 1 ≤ T) :
    energy T (fun _ => 1) ≤ (H T)^3 := by
  rw [energy_identity]
  have hp := H_pos hT
  calc
    _ ≤ ∑ r ∈ Icc 1 T, (1 / (r : ℝ)) * (H T)^2 := by
      apply sum_le_sum
      intro r hr
      have hr0 : 0 < r := (mem_Icc.mp hr).1
      have hφ : (Nat.totient r : ℝ) ≤ r := by exact_mod_cast Nat.totient_le r
      have hn : 0 ≤ multiples T (fun i => 1 / (i : ℝ)) r := by
        apply sum_nonneg
        intro i _
        split <;> positivity
      calc
        _ ≤ (r : ℝ) * (H T / r)^2 :=
          mul_le_mul hφ (pow_le_pow_left₀ hn (multiples_harmonic hr0) _) (sq_nonneg _)
            (by positivity)
        _ = _ := by field_simp
    _ = _ := by rw [← sum_mul]; change H T * _ = _; ring

theorem energy_abs (T : ℕ) (hT : 1 ≤ T) :
    energy T (fun i => |weight T i|) ≤ (H T)^5 := by
  have hp := H_pos hT
  calc
    _ ≤ energy T (fun _ => 1) * (H T)^2 := by
      unfold energy
      rw [sum_mul]
      apply sum_le_sum
      intro i hi
      rw [sum_mul]
      apply sum_le_sum
      intro j hj
      simp only [one_mul, div_mul_eq_mul_div, sq]
      gcongr
      · exact weight_bound (mem_Icc.mp hi).1
      · exact weight_bound (mem_Icc.mp hj).1
    _ ≤ (H T)^3 * (H T)^2 :=
      mul_le_mul_of_nonneg_right (energy_unit T hT) (sq_nonneg _)
    _ = _ := by ring

end MaxOrder.Sieve
