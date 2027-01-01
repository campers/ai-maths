module

public import PrimeSlices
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

open Chebyshev Filter

/-- The exact theorem used from the external library. -/
def PsiBound : Prop := ∃ c > 0, ∃ C > 0, ∀ t : ℝ, 1 ≤ t →
  |psi t - t| ≤ C * t * exp (-c * √(log t))

theorem log_threshold {R t c : ℝ} (hr : 100 ≤ R) (hc : 0 < c)
    (hc' : 2048 / c^2 ≤ R) (ht : R^3/32 ≤ log t) :
    10*R ≤ log t ∧ 5*R ≤ c*√(log t) := by
  have hp : 0 < R := by linarith
  have h2 : 320 ≤ R^2 := by nlinarith
  have hl : 10*R ≤ log t := by linarith [mul_le_mul_of_nonneg_right h2 hp.le]
  have ht0 : 0 ≤ log t := by linarith
  rw [div_le_iff₀ (by positivity)] at hc'
  have he : (5*R)^2 ≤ (c*√(log t))^2 := by
    rw [mul_pow c, Real.sq_sqrt ht0]
    linarith [mul_le_mul_of_nonneg_right hc' (sq_nonneg R),
      mul_le_mul_of_nonneg_left ht (sq_nonneg c),sq_nonneg R]
  exact ⟨hl,le_of_sq_le_sq he (by positivity)⟩

theorem theta_bound {c C D R t : ℝ} (hc : 0 < c) (hC : 0 < C) (hD : 0 ≤ D)
    (hp : ∀ t : ℝ, 1 ≤ t → |psi t - t| ≤ C * t * exp (-c * √(log t)))
    (hq : ∀ t : ℝ, psi t - theta t ≤ D * √t)
    (hr : 100 ≤ R) (hc' : 2048 / c^2 ≤ R) (hcd : C+D ≤ R)
    (ht0 : 0 < t) (ht : R^3/32 ≤ log t) :
    |theta t - t| ≤ exp (-4*R) * t := by
  obtain ⟨hl,hc1⟩ := log_threshold hr hc hc' ht
  have ht1 : 1 ≤ t := by
    rw [← log_le_log_iff zero_lt_one ht0,log_one]
    linarith
  have hu : √t ≤ t * exp (-5*R) := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_sqrt ht0.le,
      log_mul ht0.ne' (exp_pos _).ne',log_exp]
    linarith
  have he := (hp t ht1).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (show -c*√(log t) ≤ -5*R by linarith)) (by positivity))
  have hd := (hq t).trans (mul_le_mul_of_nonneg_left hu hD)
  have hcd' := hcd.trans (show R ≤ exp R by linarith [add_one_le_exp R])
  calc
    _ ≤ (C+D)*t*exp (-5*R) := by
      rw [abs_le] at he ⊢
      constructor <;> linarith [theta_le_psi t, show 0 ≤ D*t*exp (-5*R) by positivity]
    _ ≤ exp R*t*exp (-5*R) := by gcongr
    _ = _ := by rw [mul_right_comm, ← exp_add,show R + -5*R = -4*R by ring]

theorem scales (hin : PsiBound) :
    ∀ᶠ R : ℝ in atTop, Scale R (exp R) (exp (exp R)) (1/R) (exp (-4*R)) := by
  obtain ⟨c,hc,C,hC,hp⟩ := hin
  obtain ⟨D,hq⟩ := psi_sub_theta_le_mul_sqrt
  have hq' (t : ℝ) : psi t - theta t ≤ |D| * √t :=
    (hq t).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sqrt_nonneg _))
  filter_upwards [eventually_ge_atTop (100:ℝ),eventually_ge_atTop (2048 / c^2),
    eventually_ge_atTop (C+|D|)] with R hr hc' hcd
  exact ⟨hr,rfl,rfl,one_div_mul_cancel (by linarith),rfl,
    fun _ ht => theta_bound hc hC (abs_nonneg _) hp hq' hr hc' hcd ht⟩

end MaxOrder.Main
