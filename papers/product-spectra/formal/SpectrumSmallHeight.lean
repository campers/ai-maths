module

public import SpectrumDegreeCap
public import Mathlib.NumberTheory.Height.MvPolynomial

/-! Elementary bounds for heights over a field with admissible absolute values. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {K : Type*} [Field K] [Height.AdmissibleAbsValues K]

open Height

/-- We use the logarithmic heights scaled by the degree of the ambient number field. -/
abbrev wt (K : Type*) [Field K] [AdmissibleAbsValues K] : ℝ := totalWeight K

theorem wt_nonneg (K : Type*) [Field K] [AdmissibleAbsValues K] : 0 ≤ wt K := Nat.cast_nonneg _

theorem log_two (K : Type*) [Field K] [AdmissibleAbsValues K] :
    wt K * Real.log 2 ≤ wt K := by
  apply mul_le_of_le_one_right (wt_nonneg K)
  linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem cast_height (K : Type*) [Field K] [AdmissibleAbsValues K] (n : ℕ) :
    logHeight₁ (n:K) ≤ wt K * Real.log n := by
  simpa [wt] using logHeight₁_sum_le (Finset.range n) (fun _ => (1:K))

theorem small_height (K : Type*) [Field K] [AdmissibleAbsValues K] (n : ℕ) :
    logHeight₁ (n:K) ≤ (n:ℝ) * wt K := by
  rcases n.eq_zero_or_pos with hn|hn
  · simp [hn]
  rw [mul_comm]
  exact (cast_height K n).trans (mul_le_mul_of_nonneg_left
    ((Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < n)).trans (by linarith)) (wt_nonneg K))

theorem addH (x y : K) :
    logHeight₁ (x + y) ≤ wt K + logHeight₁ x + logHeight₁ y :=
  (logHeight₁_add_le x y).trans (add_le_add_left (add_le_add_left (log_two K) _) _)

theorem subH (x y : K) :
    logHeight₁ (x - y) ≤ wt K + logHeight₁ x + logHeight₁ y :=
  (logHeight₁_sub_le x y).trans (add_le_add_left (add_le_add_left (log_two K) _) _)

theorem divH (x y : K) :
    logHeight₁ (x / y) ≤ logHeight₁ x + logHeight₁ y := by
  rw [div_eq_mul_inv]
  simpa only [logHeight₁_inv] using logHeight₁_mul_le x y⁻¹

/-- Scalar arithmetic suffices for a quadratic when a sharp constant is unnecessary. -/
theorem quadraticH {a b c t : K} (ha : a ≠ 0) (he : a*t^2 = b*t+c) :
    logHeight₁ t ≤ wt K + logHeight₁ a + logHeight₁ b + logHeight₁ c := by
  have ht : t^2 = (b*t+c)/a := by
    rw [eq_div_iff ha,mul_comm,he]
  have h := divH (b*t+c) a
  rw [← ht,logHeight₁_pow] at h
  push_cast at h
  linarith only [h,addH (b*t) c,logHeight₁_mul_le b t]

end Sumsets.Spectra.IntegerFamily
