module

public import FirstTest
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section
namespace MaxOrder.Osc
open Finset Real

open scoped ComplexConjugate

/-- Real part of the correlation on a common interval. -/
def corr (z : ℕ → ℕ → ℂ) (n i j : ℕ) :=
  ∑ t ∈ range n, (z i t * conj (z j t)).re

theorem corr_comm (z : ℕ → ℕ → ℂ) (n i j : ℕ) :
    corr z n i j = corr z n j i := by
  apply sum_congr rfl
  intro t _
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem corr_diag (z : ℕ → ℕ → ℂ) (n i : ℕ) (hz : ∀ t, ‖z i t‖ = 1) :
    corr z n i i = n := by
  simp [corr, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]

theorem corr_expand (z : ℕ → ℕ → ℂ) (n Q : ℕ) :
    ∑ t ∈ range n, ‖∑ i ∈ range Q, z i t‖^2 =
    ∑ i ∈ range Q, ∑ j ∈ range Q, corr z n i j := by
  have hs (t : ℕ) :
      ‖∑ i ∈ range Q, z i t‖^2 =
      ∑ i ∈ range Q, ∑ j ∈ range Q, (z i t * conj (z j t)).re := by
    let s := ∑ i ∈ range Q, z i t
    have hh : ‖s‖^2 = (s * conj s).re := by rw [Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
    rw [hh]
    simp only [s, map_sum, sum_mul_sum, Complex.re_sum]
  simp_rw [hs]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  rfl

theorem cauchy (v : ℕ → ℂ) (n : ℕ) :
    ‖∑ t ∈ range n, v t‖ ^ 2 ≤ n * ∑ t ∈ range n, ‖v t‖ ^ 2 := by
  have h := sum_mul_sq_le_sq_mul_sq (range n) (fun _ => (1:ℝ)) (fun t => ‖v t‖)
  simp only [one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _).trans h

theorem corr_total {z : ℕ → ℕ → ℂ} {n Q : ℕ} {B : ℝ}
    (hB : 0 ≤ B) (hz : ∀ i t, ‖z i t‖ = 1)
    (hc : ∀ i ∈ range Q, ∀ j < i, corr z n i j ≤ B) :
    ‖∑ i ∈ range Q, ∑ t ∈ range n, z i t‖^2 ≤ n * (Q * (n + Q * B)) := by
  rw [sum_comm]
  refine (cauchy _ _).trans ?_
  rw [corr_expand]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ i ∈ range Q, ∑ j ∈ range Q, ((if i = j then (n:ℝ) else 0) + B) := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      rcases lt_trichotomy j i with h | rfl | h
      · rw [ite_eq_right h.ne', zero_add]
        exact hc _ hi _ h
      · rw [corr_diag _ _ _ (hz j), ite_eq_left rfl]
        exact le_add_of_nonneg_right hB
      · rw [corr_comm, ite_eq_right h.ne, zero_add]
        exact hc _ hj _ h
    _ = ∑ _i ∈ range Q, ((n:ℝ) + Q * B) := by
      apply sum_congr rfl
      intro i hi
      rw [sum_add_distrib, sum_ite_eq, ite_eq_left hi, sum_const, card_range, nsmul_eq_mul]
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

theorem unit_conj (x : ℝ) : conj (unit x) = unit (-x) := by
  simp only [unit, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    Complex.ofReal_neg, neg_mul, mul_neg]

theorem unit_sub (x y : ℝ) : unit x * conj (unit y) = unit (x-y) := by
  rw [unit_conj, ← unit_add, sub_eq_add_neg]

def translates (f : ℝ → ℝ) (a : ℝ) (r i t : ℕ) : ℂ :=
  unit (f (a + ↑(i*r : ℕ) + t))

theorem corr_translates (f : ℝ → ℝ) (a : ℝ) (n r i j : ℕ) :
    corr (translates f a r) n i j =
    (signal (delta ((i:ℝ)*r-j*r) f) (a + ↑(j*r:ℕ)) n).re := by
  rw [signal, Complex.re_sum]
  apply sum_congr rfl
  intro t _
  unfold translates delta
  rw [unit_sub]
  push_cast
  congr 4
  ring

end MaxOrder.Osc
