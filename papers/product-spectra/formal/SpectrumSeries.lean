module

public import SpectrumVisit

/-! The cost of the visit has a finite evaluation. At b=0 its closed form is h(y). -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Duo

variable {W x y a b u v r t d g s : ℝ}

namespace Allowed
variable (h : Allowed W x y a b)
local notation "T₀" => down W x y a b
local notation "t₀" => turn x y a b
local notation "c₀" => history W x y a b
local notation "P₀" => partialCost W x y a b
local notation "G₀" => visitCost W x y a b
local notation "τ₀" => inverse x a (visitCost W x y a b)
include h

theorem tail_ratio {j : ℕ} (hj : a*c₀ j ≤ b) : T₀ j = W := by
  have he : c₀ (j+1) = a*c₀ j/(W-x) := by
    rw [history,max_eq_left]
    exact (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hj)
      (sub_nonneg.mpr h.xy.le)).trans
      (div_pos (mul_pos h.ap (h.hist_pos _)) (sub_pos.mpr h.xw)).le
  apply mul_right_cancel₀ (h.hist_pos (j+1)).ne'
  linarith only [h.balance j,(eq_div_iff (sub_pos.mpr h.xw).ne').mp he]

theorem initial {n : ℕ} (hn : a*c₀ n ≤ b) :
    G₀ = finalCost W x y a b (cost x a W) n := by
  have hh (m : ℕ) (hm : n ≤ m) : a*c₀ m ≤ b ∧
      finalCost W x y a b (cost x a W) m = finalCost W x y a b (cost x a W) n := by
    induction m, hm using Nat.le_induction with
    | base => exact ⟨hn,rfl⟩
    | succ j _ ih =>
      constructor
      · have hu := (h.shrink j (h.hist_le j).2).trans
          (mul_le_of_le_one_left (h.hist_pos _).le h.ratio₀.le)
        exact (mul_le_mul_of_nonneg_left hu h.ap.le).trans ih.1
      rw [h.change,h.tail_ratio ih.1,h.fixed h.turn_le]
      exact ih.2
  exact tendsto_nhds_unique (h.final_limit _) (tendsto_const_nhds.congr'
    ((eventually_ge_atTop n).mono fun m hm => (hh m hm).2.symm))

theorem eventually_fixed (hb : 0 < b) :
    ∃ n, a*c₀ n ≤ b ∧ G₀ = finalCost W x y a b (cost x a W) n := by
  obtain ⟨n,hn⟩ := ((h.vanishes.const_mul a).eventually
    (eventually_lt_nhds (show a*0 < b by simpa))).exists
  exact ⟨n,hn.le,h.initial hn.le⟩

theorem at_zero (hb : b = 0) : G₀ = cost x a y := by
  have hu : t₀ = y := by
    apply mul_right_cancel₀ h.gap.ne'
    linarith only [h.turn_eq,congrArg (x * ·) hb,congrArg (y * ·) hb]
  have ht (j : ℕ) : T₀ j = y := by
    have he : c₀ (j+1) = a*c₀ j/(y-x) := by
      rw [history,show a*c₀ j-b = a*c₀ j by rw [hb,sub_zero],max_eq_right]
      exact div_le_div_of_nonneg_left (mul_pos h.ap (h.hist_pos _)).le
        (sub_pos.mpr h.xy) (sub_le_sub_right h.yw.le _)
    apply mul_right_cancel₀ (h.hist_pos (j+1)).ne'
    linarith only [h.balance j,(eq_div_iff (sub_pos.mpr h.xy).ne').mp he]
  have hh (j : ℕ) : finalCost W x y a b (cost x a y) j = cost x a y := by
    induction j with
    | zero => exact begin_cost
    | succ j ih => rw [h.change,ht,h.fixed hu.le];exact ih
  exact tendsto_nhds_unique (h.final_limit _)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun j => (hh j).symm))

end Allowed
end Sumsets.Spectra.Duo
