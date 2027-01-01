module

public import LogCut
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.NumberTheory.AbelSummation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section
namespace MaxOrder.Main
open Finset Real

open MeasureTheory Chebyshev

/-!
## Prime powers between two real cutoffs

The prime number theorem is needed only on the closed interval [a,b].
Partial summation costs at most 3 ε b^j, uniformly for j ≥ 2.
-/

def primes (a b : ℝ) : Finset ℕ := (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime
def weighted (j : ℕ) (a b : ℝ) :=
  ∑ p ∈ primes a b, (p:ℝ)^(j-1) * log p

def coeff (n : ℕ) : ℝ := if n.Prime then log n else 0

theorem coeff_sum (x : ℝ) : (∑ p ∈ Icc 0 ⌊x⌋₊, coeff p) = theta x := by
  rw [theta_eq_sum_Icc, sum_filter]
  rfl

theorem weighted_abel {k : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    weighted (k+1) a b =
      b^k * theta b - a^k * theta a -
        ∫ t in Set.Ioc a b, (k:ℝ) * t^(k-1) * theta t := by
  have hd : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ (fun x : ℝ => x^k) t :=
    fun t _ => (hasDerivAt_pow k t).differentiableAt
  have hi : Continuous (deriv (fun x : ℝ => x^k)) := by
    rw [show (deriv (fun x : ℝ => x^k)) = fun x => (k:ℝ) * x^(k-1) from
      funext (fun _ => deriv_pow_field k)]
    exact continuous_const.mul (continuous_id.pow _)
  have h := sum_mul_eq_sub_sub_integral_mul coeff ha hab hd hi.integrableOn_Icc
  simp only [coeff_sum, deriv_pow_field] at h
  rw [← h, weighted, primes, sum_filter]
  apply sum_congr rfl
  intro p _
  simp only [coeff, mul_ite, mul_zero, Nat.add_sub_cancel]

theorem weighted_int (k : ℕ) {a b : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun t => (k:ℝ) * t^(k-1) * theta t) (Set.Ioc a b) := by
  have hc : Continuous (fun t : ℝ => (k:ℝ) * t^(k-1)) :=
    continuous_const.mul (continuous_id.pow _)
  have hh := integrableOn_mul_sum_Icc coeff (m := 0) ha
    (hc.integrableOn_Icc (b := b) (μ := volume))
  simp only [coeff_sum] at hh
  exact hh.mono_set Set.Ioc_subset_Icc_self

theorem compare_int {k : ℕ} {a b ε : ℝ} (hk : 1 ≤ k) (ha : 0 ≤ a) (hab : a ≤ b)
    (hθ : ∀ t ∈ Set.Icc a b, |theta t - t| ≤ ε*t) :
    |(∫ t in Set.Ioc a b, (k:ℝ) * t^(k-1) * theta t) -
      (k:ℝ) * ((b^(k+1)-a^(k+1))/(k+1:ℝ))| ≤
      ε*(k:ℝ) * ((b^(k+1)-a^(k+1))/(k+1:ℝ)) := by
  have hi : IntegrableOn (fun t : ℝ => t^k) (Set.Ioc a b) :=
    ((continuous_id.pow k).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have he := integral_pow (a := a) (b := b) k
  rw [intervalIntegral.integral_of_le hab] at he
  rw [← he, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub (weighted_int k ha) (hi.const_mul _), ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (hi.const_mul _)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
  have hp := ha.trans ht.1.le
  have hq : t^(k-1)*t = t^k := by rw [← pow_succ, Nat.sub_add_cancel hk]
  rw [Real.norm_eq_abs]
  calc
    _ = |(k:ℝ) * t^(k-1) * (theta t - t)| := by rw [mul_sub, mul_assoc _ _ t, hq]
    _ ≤ (k:ℝ) * t^(k-1) * (ε*t) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (k:ℝ) * t^(k-1))]
      exact mul_le_mul_of_nonneg_left (hθ t (Set.Ioc_subset_Icc_self ht)) (by positivity)
    _ = _ := by rw [← hq]; ring

theorem edge_theta {k : ℕ} {a b x ε : ℝ} (ha : 0 ≤ a)
    (hθ : ∀ t ∈ Set.Icc a b, |theta t - t| ≤ ε*t) (hx : x ∈ Set.Icc a b) :
    |x^k * theta x - x^(k+1)| ≤ ε*x^(k+1) := by
  have hp := ha.trans hx.1
  have ht := mul_le_mul_of_nonneg_left (hθ x hx) (pow_nonneg hp k)
  rw [pow_succ, ← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg hp k)]
  exact ht.trans_eq (by ring)

theorem weighted_error {a b ε : ℝ} {j : ℕ}
    (hj : 2 ≤ j) (ha : 0 ≤ a) (hab : a ≤ b) (hε : 0 ≤ ε)
    (hθ : ∀ t ∈ Set.Icc a b, |theta t - t| ≤ ε*t) :
    |weighted j a b - (b^j-a^j)/(j:ℝ)| ≤ 3*ε*b^j := by
  cases j with
  | zero => omega
  | succ k =>
    have hb := ha.trans hab
    have hk : 1 ≤ k := by omega
    have ht := compare_int hk ha hab hθ
    have ha' := edge_theta (k := k) ha hθ (Set.left_mem_Icc.mpr hab)
    have hb' := edge_theta (k := k) ha hθ (Set.right_mem_Icc.mpr hab)
    have hp : ε*a^(k+1) ≤ ε*b^(k+1) := by gcongr
    have hh : ε*(k:ℝ) * ((b^(k+1)-a^(k+1))/((k:ℝ)+1)) ≤ ε*b^(k+1) := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      linarith [show 0 ≤ ε*(k:ℝ)*a^(k+1) by positivity,
        show 0 ≤ ε*b^(k+1) by positivity]
    have he : (k:ℝ)*((b^(k+1)-a^(k+1))/((k:ℝ)+1)) +
        ((b^(k+1)-a^(k+1))/((k:ℝ)+1)) = b^(k+1)-a^(k+1) := by
      field_simp
    rw [weighted_abel ha hab, Nat.cast_add, Nat.cast_one]
    rw [abs_le] at ha' hb' ht ⊢
    constructor <;> linarith

end MaxOrder.Main
