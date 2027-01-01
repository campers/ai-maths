module

public import SpectrumFixedCost

/-! The successive backward ratios are ordered. The forward descent runs through them in reverse. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Duo

variable {W x y a b u v r t d g s : ℝ}

@[expose] def down (W x y a b : ℝ) (n : ℕ) :=
  x+a*history W x y a b n/history W x y a b (n+1)

namespace Allowed
variable (h : Allowed W x y a b)
local notation "T₀" => down W x y a b
local notation "t₀" => turn x y a b
local notation "c₀" => history W x y a b
include h

theorem hist_pos (j : ℕ) : 0 < c₀ j := by
  induction j with
  | zero => rw [history];exact one_pos
  | succ j ih =>
    rw [history]
    exact (div_pos (mul_pos h.ap ih) (sub_pos.mpr h.xw)).trans_le (le_max_left _ _)

theorem minimum (j : ℕ) : a*c₀ j ≤ c₀ (j+1)*(W-x) :=
  (div_le_iff₀ (sub_pos.mpr h.xw)).mp (by rw [history]; exact le_max_left _ _)

theorem second (j : ℕ) : a*c₀ j-b ≤ c₀ (j+1)*(y-x) :=
  (div_le_iff₀ (sub_pos.mpr h.xy)).mp (by rw [history]; exact le_max_right _ _)

theorem ratio₀ : a/(t₀-x) < 1 :=
  (div_lt_one h.turn_gap).mpr (by linarith only [h.turn_gt])

theorem shrink (j : ℕ) (hc : c₀ j ≤ 1) :
    c₀ (j+1) ≤ a/(t₀-x)*c₀ j := by
  rw [history,div_mul_eq_mul_div]
  refine max_le (div_le_div_of_nonneg_left (mul_pos h.ap (h.hist_pos _)).le
    h.turn_gap (sub_le_sub_right h.turn_le _)) ?_
  apply (div_le_div_iff₀ (sub_pos.mpr h.xy) h.turn_gap).mpr
  linarith only [congrArg (· * c₀ j) h.turn_eq,
    mul_le_mul_of_nonneg_right hc (mul_nonneg h.bp h.turn_gap.le)]

theorem hist_le (j : ℕ) : c₀ j ≤ (a/(t₀-x))^j ∧ c₀ j ≤ 1 := by
  induction j with
  | zero => norm_num [history]
  | succ j ih =>
    have hp := (div_pos h.ap h.turn_gap).le
    refine ⟨(h.shrink j ih.2).trans ?_,(h.shrink j ih.2).trans ?_⟩
    · rw [pow_succ']
      exact mul_le_mul_of_nonneg_left ih.1 hp
    exact (mul_le_of_le_one_left (h.hist_pos _).le h.ratio₀.le).trans ih.2

theorem vanishes : Tendsto c₀ atTop (𝓝 0) :=
  squeeze_zero (fun n => (h.hist_pos n).le) (fun n => (h.hist_le n).1)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos h.ap h.turn_gap).le h.ratio₀)

theorem balance (j : ℕ) : (T₀ j-x)*c₀ (j+1) = a*c₀ j := by
  rw [down,add_sub_cancel_left,div_mul_cancel₀ _ (h.hist_pos _).ne']

theorem step_len (j : ℕ) : length x a (T₀ j) * c₀ (j+1) = c₀ j := by
  rw [length,div_mul_eq_mul_div,h.balance,mul_div_cancel_left₀ _ h.ap.ne']

theorem step_range (j : ℕ) : T₀ j ∈ Icc t₀ W := by
  have hh := h.shrink j (h.hist_le j).2
  rw [div_mul_eq_mul_div,le_div_iff₀ h.turn_gap] at hh
  constructor <;> apply le_of_mul_le_mul_right _ (h.hist_pos (j+1)) <;>
    linarith only [h.balance j,h.minimum j,hh]

theorem ordered : Monotone T₀ := by
  apply monotone_nat_of_le_succ
  intro n
  have hle := (h.shrink n (h.hist_le n).2).trans
    (mul_le_of_le_one_left (h.hist_pos n).le h.ratio₀.le)
  have hr : c₀ (n+2) * c₀ n ≤ c₀ (n+1) * c₀ (n+1) := by
    rw [history, max_mul_of_nonneg _ _ (h.hist_pos n).le,
      div_mul_eq_mul_div,div_mul_eq_mul_div]
    apply max_le
    · apply (div_le_iff₀ (sub_pos.mpr h.xw)).mpr
      linarith only [mul_le_mul_of_nonneg_right (h.minimum n) (h.hist_pos (n+1)).le]
    apply (div_le_iff₀ (sub_pos.mpr h.xy)).mpr
    linarith only [mul_le_mul_of_nonneg_right (h.second n) (h.hist_pos (n+1)).le,
      mul_le_mul_of_nonneg_left hle h.bp]
  unfold down
  apply add_le_add_right
  apply (div_le_div_iff₀ (h.hist_pos _) (h.hist_pos _)).mpr
  linarith only [mul_le_mul_of_nonneg_left hr h.ap.le]

end Allowed
end Sumsets.Spectra.Duo
