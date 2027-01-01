module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public noncomputable section
namespace MaxOrder.Sieve
open Real

theorem log_two_bounds : (1:ℝ)/2 ≤ log 2 ∧ log 2 ≤ 1 := by
  have h := log_le_sub_one_of_pos (x := (2:ℝ)⁻¹) (by norm_num)
  rw [log_inv] at h
  constructor <;> linarith [log_le_sub_one_of_pos (x := 2) (by norm_num)]

end MaxOrder.Sieve
