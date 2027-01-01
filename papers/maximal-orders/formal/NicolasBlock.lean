module

public import ShiftedPhase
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

open Real

/-- Contribution of one prime, divided by the parameter ρ = exp Z. -/
def term (Z : ℝ) (s p : ℕ) := (p : ℝ)^(⌊level Z s p⌋₊ - 1) / exp Z

def block (P : ℕ) (Z : ℝ) (s : ℕ) :=
  ∑ p ∈ Ioc P (2*P) with Nat.Prime p, term Z s p

theorem level_floor {t : ℝ} (ht : 1 ≤ t) :
    (↑(⌊t⌋₊ - 1 : ℕ) : ℝ) = t - Int.fract t - 1 := by
  rw [Nat.cast_sub ((Nat.one_le_floor_iff _).mpr ht), Nat.cast_one,
    Int.self_sub_fract, ← Int.floor_toNat]
  have h : (↑⌊t⌋.toNat : ℤ) = ⌊t⌋ := Int.toNat_of_nonneg
    (Int.floor_nonneg.mpr (zero_le_one.trans ht))
  exact congrArg (fun x : ℝ => x - 1) (by exact_mod_cast h)

theorem term_identity {Z : ℝ} {s p : ℕ} (hp : 0 < p) (hl : 0 < log p)
    (hk : 1 ≤ level Z s p) :
    term Z s p = log p * exp (offset s p) / p *
      exp (-(Int.fract (level Z s p) * log p)) := by
  have h : (0:ℝ) < p := Nat.cast_pos.mpr hp
  have he : level Z s p * log p = Z + log (log p) + offset s p := by
    unfold level
    exact div_mul_cancel₀ _ hl.ne'
  unfold term
  conv_lhs =>
    lhs
    arg 1
    rw [← Real.exp_log h]
  rw [← Real.exp_natCast_mul, level_floor hk, ← exp_sub]
  have hf : (level Z s p - Int.fract (level Z s p) - 1) * log p - Z =
      log (log p) + offset s p - log p + -(Int.fract (level Z s p) * log p) := by
    linear_combination he
  rw [hf, exp_add, exp_sub, exp_add, Real.exp_log hl, Real.exp_log h]

theorem exp_offset {s p : ℕ} (hs : s ≤ 2) (hp : 5 ≤ p) : exp (offset s p) ≤ 2 := by
  have hn := (offset_bounds hs hp).2
  have hl := Real.add_one_le_exp (-(offset s p))
  rw [Real.exp_neg, inv_eq_one_div] at hl
  have h : (1:ℝ)/2 ≤ 1/exp (offset s p) := by linarith
  rw [div_le_div_iff₀ (by norm_num) (Real.exp_pos _)] at h
  linarith

theorem term_bound {P p s j : ℕ} {Z : ℝ} (hs : s ≤ 2) (hP : 0 < P)
    (hL : 3000 ≤ log P) (hp : p ∈ bandPrimes P Z s j) (hZ : log P + 1 ≤ Z) :
    term Z s p ≤ 4 * log P / P * exp (-(j : ℝ)) := by
  obtain ⟨hi, _, hj⟩ := mem_filter.mp hp
  obtain ⟨hp5, h, h'⟩ := dyadic_logs hP hL hi
  have hpos : 0 < log P := by linarith
  have hp0 : 0 < p := by omega
  rw [term_identity hp0 (hpos.trans_le h) (level_ge hs hP hL hi hZ)]
  have hv : (j : ℝ) ≤ log P * Int.fract (level Z s p) := by
    rw [← hj]
    exact (band_bounds _ hpos).2.1
  have hb : log p * exp (offset s p) ≤ 4 * log P := by
    calc
      _ ≤ (2 * log P) * 2 := by
        apply mul_le_mul (by linarith) (exp_offset hs hp5) (Real.exp_pos _).le (by positivity)
      _ = _ := by ring
  have hq : (P:ℝ) ≤ p := by exact_mod_cast (mem_Ioc.mp hi).1.le
  have hu : (j:ℝ) ≤ Int.fract (level Z s p) * log p := by
    rw [mul_comm]
    exact hv.trans (mul_le_mul_of_nonneg_right h (Int.fract_nonneg _))
  gcongr

theorem geom_decay (N : ℕ) : (∑ j ∈ range N, exp (-(j : ℝ))) ≤ 2 := by
  have h : exp (-1) ≤ (1:ℝ)/2 := by
    rw [exp_neg, inv_eq_one_div, div_le_div_iff₀ (exp_pos _) (by norm_num)]
    linarith [add_one_le_exp 1]
  calc
    _ ≤ ∑ j ∈ range N, ((1:ℝ)/2)^j := by
      apply sum_le_sum
      intro j _
      rw [show -(j:ℝ) = j * (-1:ℝ) by ring, exp_natCast_mul]
      exact pow_le_pow_left₀ (exp_pos _).le h _
    _ ≤ _ := by
      have ha := geom_sum_mul ((1:ℝ)/2) N
      have hb : 0 ≤ ((1:ℝ)/2)^N := by positivity
      linarith

theorem band_upper {P s : ℕ} {Z : ℝ} (j : ℕ) (hP : 0 < P) (hs : s ≤ 2)
    (hL : 3000 ≤ log P) (hZ : log P + 1 ≤ Z) (hc : Cancellation P (fun p => Z / log p)) :
    (∑ p ∈ bandPrimes P Z s j, term Z s p) ≤
      15424 / log P * exp (-(j:ℝ)) := by
  have hl : 0 < log P := by linarith
  calc
    _ ≤ ∑ _p ∈ bandPrimes P Z s j, 4 * log P / P * exp (-(j:ℝ)) :=
      sum_le_sum fun _ hp => term_bound hs hP hL hp hZ
    _ ≤ 3856 * (P:ℝ) / (log P)^2 * (4 * log P / P * exp (-(j:ℝ))) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (band_count Z j hP hs hL hc) (by positivity)
    _ = _ := by field_simp; ring

/-- One dyadic block of either of Nicolas's normalized sums. The only analytic
hypothesis besides the parameter range is cancellation for Z/log t on integer multiples. -/
theorem block_bound {P s : ℕ} {Z : ℝ} (hP : 0 < P) (hs : s ≤ 2)
    (hL : 3000 ≤ log P) (hZ : log P + 1 ≤ Z) (hc : Cancellation P (fun p => Z / log p)) :
    block P Z s ≤ 30848 / log P := by
  let K := ⌊log P⌋₊ + 1
  have hl : 0 < log P := by linarith
  have hf (p : ℕ) (_ : p ∈ (Ioc P (2*P)).filter Nat.Prime) :
      band (log P) (level Z s p) ∈ range K := (band_bounds _ hl).1
  calc
    _ = ∑ j ∈ range K, ∑ p ∈ bandPrimes P Z s j, term Z s p := by
      unfold block bandPrimes
      rw [← sum_fiberwise_of_maps_to hf]
      simp only [filter_filter]
    _ ≤ ∑ j ∈ range K, 15424 / log P * exp (-(j:ℝ)) :=
      sum_le_sum fun j _ => band_upper j hP hs hL hZ hc
    _ ≤ 15424 / log P * 2 := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (geom_decay K) (by positivity)
    _ = _ := by ring

end MaxOrder.Sieve
