module

public import SpectrumDuo

/-! Admissible data put the last descent ratio between y and W. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Duo

variable {W x y a b u v r t d g s : ℝ}

namespace Allowed
variable (h : Allowed W x y a b)

local notation "t₀" => turn x y a b
local notation "c₀" => history W x y a b
local notation "P₀" => partialCost W x y a b
local notation "G₀" => visitCost W x y a b
local notation "τ₀" => inverse x a (visitCost W x y a b)
include h

theorem base : 1 ≤ x := h.1
theorem xy : x < y := h.2.1
theorem yw : y < W := h.2.2.1
theorem xw : x < W := h.xy.trans h.yw
theorem xp : 0 < x := zero_lt_one.trans_le h.base
theorem yp : 0 < y := h.xp.trans h.xy
theorem wp : 0 < W := h.yp.trans h.yw
theorem wy : 1 < y := h.base.trans_lt h.xy
theorem ww : 1 < W := h.wy.trans h.yw
theorem ap : 0 < a := h.2.2.2.1
theorem cap : a*W ≤ W-x := (le_div_iff₀ h.wp).mp h.2.2.2.2.1
theorem small : a < 1 := by
  apply lt_of_mul_lt_mul_right _ h.wp.le
  linarith only [h.cap,h.xp]
theorem bp : 0 ≤ b := h.2.2.2.2.2.1
theorem chord : (1-b)*x ≤ (1-a)*y := (div_le_div_iff₀ h.yp h.xp).mp h.2.2.2.2.2.2.1
theorem slope : b*(W-x) ≤ a*(W-y) :=
  (div_le_div_iff₀ (sub_pos.mpr h.yw) (sub_pos.mpr h.xw)).mp h.2.2.2.2.2.2.2
theorem gap : 0 < a-b := by
  apply pos_of_mul_pos_left _ (sub_pos.mpr h.xw).le
  linarith only [h.slope,mul_pos h.ap (sub_pos.mpr h.xy)]
theorem coeff : 0 < x-1+a := add_pos_of_nonneg_of_pos (sub_nonneg.mpr h.base) h.ap

theorem turn_eq : (t₀-x)*(a-b) = a*(y-x) := by
  rw [turn,add_sub_cancel_left,div_mul_cancel₀ _ h.gap.ne']

theorem turn_le : t₀ ≤ W := by
  apply le_of_mul_le_mul_right _ h.gap
  linarith only [h.turn_eq,h.slope]

theorem turn_ge : y ≤ t₀ := by
  apply le_of_mul_le_mul_right _ h.gap
  linarith only [h.turn_eq,mul_nonneg h.bp (sub_pos.mpr h.xy).le]

theorem turn_cap : a*t₀ ≤ t₀-x := by
  apply le_of_mul_le_mul_right _ h.gap
  linarith only [congrArg (a * ·) h.turn_eq,h.turn_eq,mul_le_mul_of_nonneg_left h.chord h.ap.le]

theorem turn_one : 1 < t₀ := h.wy.trans_le h.turn_ge
theorem turn_gt : x+a < t₀ := by
  linarith only [h.turn_cap,mul_lt_mul_of_pos_left h.turn_one h.ap]
theorem turn_gap : 0 < t₀-x := sub_pos.mpr (h.xy.trans_le h.turn_ge)
theorem cap_at (ht : t₀ ≤ t) : a*t ≤ t-x := by
  linarith only [h.turn_cap,mul_le_mul_of_nonneg_left ht (sub_pos.mpr h.small).le]

theorem score_at (ht : t₀ ≤ t) : b*(t-x) ≤ a*(t-y) := by
  linarith only [h.turn_eq,mul_le_mul_of_nonneg_left ht h.gap.le]

end Allowed
end Sumsets.Spectra.Duo
