module

public import ProductResidual

/-! The spectrum on a prescribed level set, with examples at the first two test pairs. -/

public section
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.MulGrid
open Sumsets.Back

variable {z r s u a w θ v : ℝ}

theorem order_cutoff (hr : 2 ≤ r) (hw : 2 ≤ w) (hs : r*(r+1) < s) :
    Exact w ⊆ Exact r * Exact s ↔ w ≤ r*(s-2*r)/(s-r*(r+1)) := by
  have hp : 0 < r := by linarith
  rw [((target_spectrum r w hr hw).1 s (by nlinarith)).1,Rate,div_mul_eq_mul_div,
    div_le_iff₀ (by positivity),le_div_iff₀ (sub_pos.mpr hs)]
  constructor <;> intro h <;> linarith only [h]

theorem first_cutoff (hw : 2 ≤ w) : Exact w ⊆ Exact 2 * Exact 7 ↔ w ≤ 6 := by
  rw [order_cutoff le_rfl hw (by norm_num)]
  norm_num

theorem second_cutoff (hw : 2 ≤ w) : Exact w ⊆ Exact 2 * Exact 30 ↔ w ≤ 13/6 := by
  rw [order_cutoff le_rfl hw (by norm_num)]
  norm_num

theorem seven_level : LevelSize (Exact 2 * Exact 7) 7 (22/147) := by
  have h : (7:ℝ)-1 < Rate 2 7 7 := by norm_num [Rate]
  rw [show (22:ℝ)/147 = D 7 (Rate 2 7 7) by norm_num [D,Rate]]
  exact level_finite le_rfl (by norm_num) (by norm_num) h

theorem peak_level : LevelSize (Exact 2 * Exact 30) (30/13) (169/225) := by
  have h : (30:ℝ)/13-1 < Rate 2 30 (30/13) := by norm_num [Rate]
  rw [show (169:ℝ)/225 = D (30/13) (Rate 2 30 (30/13)) by norm_num [D,Rate]]
  exact level_finite le_rfl (by norm_num) (by norm_num) h

end Sumsets.MulGrid

namespace Sumsets
open MulGrid

theorem product_targets : ExactWindows ∧ TargetSpectrum ∧ InfiniteTargets ∧
    (∀ w : ℝ, 2 ≤ w → μH[2/w] (Exact w \ UniversalProducts) = 0) :=
  ⟨fun _ _ => exact_window,target_spectrum,infinite_targets,fun _ => universal_level⟩

end Sumsets
