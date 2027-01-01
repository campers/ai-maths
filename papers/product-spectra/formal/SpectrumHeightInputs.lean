module

public import SpectrumProjectiveBound

/-! Integer and rational parameter heights from the index comparison. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {K : Type*} [Field K] [Height.AdmissibleAbsValues K]

open Height

theorem log_base_two {x : ℝ} {m : ℕ} (hx : 0 < x) (he : x ≤ 2^m) : Real.log x ≤ m := by
  refine (Real.log_le_log hx he).trans ?_
  rw [Real.log_pow]
  apply mul_le_of_le_one_right (Nat.cast_nonneg _)
  linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem bits (K : Type*) [Field K] [AdmissibleAbsValues K] (n m : ℕ)
    (hp : 0 < n) (he : n ≤ 2^m) :
    logHeight₁ (n:K) ≤ (m:ℝ)*wt K := by
  rw [mul_comm]
  exact (cast_height K n).trans (mul_le_mul_of_nonneg_left
    (log_base_two (by positivity) (by exact_mod_cast he)) (wt_nonneg K))

theorem Root.log_range {N m : ℕ} {a b r c : ℚ} {s : ℝ} (H : Root N m a b r c s) :
    m * Real.log (414/95) ≤ Real.log N ∧ Real.log N ≤ 22*m := by
  have hp : 0 < (N:ℝ) := by have := H.large_N; exact_mod_cast (show 0 < N by omega)
  have hl := Real.log_le_log (pow_pos ell_pos m) H.elapsed.1
  have hu := Real.log_le_log hp H.elapsed.2
  rw [Real.log_pow,ell_value] at hl
  rw [Real.log_mul (by norm_num) (pow_pos ell_pos _).ne',Real.log_pow,ell_value] at hu
  have h₁ := log_base_two (m:=19) (by norm_num : (0:ℝ) < 500000) (by norm_num)
  have h₂ := mul_le_mul_of_nonneg_left
    (log_base_two (m:=3) (by norm_num : (0:ℝ) < 414/95) (by norm_num)) (Nat.cast_nonneg m)
  have hm : (1:ℝ) ≤ m := by exact_mod_cast H.index
  norm_num at h₁ h₂
  exact ⟨hl,by linarith only [hm,hu,h₁,h₂]⟩

theorem input_bound {N m : ℕ} {c : ℚ} (hi : 1 ≤ m)
    (H : c = 36/((N:ℚ)-6)) (h : Real.log N ≤ 22*m)
    (K : Type*) [Field K] [AdmissibleAbsValues K] [CharZero K] :
    logHeight₁ (c:K) ≤ 32*m*wt K := by
  rw [H]
  push_cast
  have h₁ := bits K 36 6 (by norm_num) (by norm_num)
  have h₂ := bits K 6 3 (by norm_num) (by norm_num)
  norm_num at h₁ h₂
  have h₃ := mul_le_mul_of_nonneg_left h (wt_nonneg K)
  have hm := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ m by exact_mod_cast hi) (wt_nonneg K)
  linarith only [divH (36:K) (N-6),subH (N:K) 6,cast_height K N,h₁,h₂,h₃,hm]

theorem Root.input_height {N m : ℕ} {a b r c : ℚ} {s : ℝ} (H : Root N m a b r c s)
    (K : Type*) [Field K] [AdmissibleAbsValues K] [CharZero K] :
    logHeight₁ (c:K) ≤ 32*m*wt K :=
  input_bound H.index H.input H.log_range.2 K

end Sumsets.Spectra.IntegerFamily
