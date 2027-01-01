module

public import SpectrumDrive

/-! Elementary bounds for the complete iteration (14), even after the ratios exceed W. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Three
open Sumsets.Spectra.Many Family

variable {F : Family} {d c θ : ℝ} {n k : ℕ}

namespace Drive

variable (H : Drive F d c θ n)
include H

theorem ap : 0 < F.a := by rcases H.family with rfl|rfl <;> norm_num [first, second]
theorem bp : 0 < F.b := by rcases H.family with rfl|rfl <;> norm_num [first, second]
theorem gp : 0 < F.g := by rcases H.family with rfl|rfl <;> norm_num [first, second]
theorem xp : 1 ≤ F.x := by rcases H.family with rfl|rfl <;> norm_num [first, second]
theorem yup : 1 < F.y := by unfold y; linarith only [H.xp]
theorem uy : F.y < F.u := by rcases H.family with rfl|rfl <;> norm_num [first, second, y]
theorem yz : F.y < F.z := by rcases H.family with rfl|rfl <;> norm_num [first, second, y]
theorem σp : F.a < F.σ := by rcases H.family with rfl|rfl <;> norm_num [first, second]
theorem σu : F.σ < 1 := by rcases H.family with rfl|rfl <;> norm_num [first, second]
theorem dp : 0 < d := by
  refine lt_trans ?_ H.lo
  rcases H.family with rfl|rfl <;> norm_num [first, second, low]

theorem x_length {v : ℝ} (hv : F.u ≤ v) : v ≤ F.len v := by
  rw [len, le_div_iff₀ H.ap]
  rcases H.family with rfl|rfl <;> norm_num [first, second] at hv ⊢ <;> linarith only [hv]

theorem y_length {v : ℝ} (hv : F.u ≤ v) : F.b*F.len v ≤ v-F.y := by
  rcases H.family with rfl|rfl <;> norm_num [first, second, y, len] at hv ⊢ <;> linarith only [hv]

theorem ell_ge : 1 < F.ell := (H.yup.trans H.uy).trans_le (H.x_length le_rfl)
theorem ep : 0 < F.ell := zero_lt_one.trans H.ell_ge

theorem station : (F.σ-F.a)*F.ell = F.σ+F.x-1 := by
  rcases H.family with rfl|rfl <;> norm_num [first, second, ell, len]

theorem t_gt {r : ℝ} (hr : r ≤ F.σ) : F.u < (2-r)/d-1 := by
  have hd := (lt_div_iff₀ (by linarith only [H.uy,H.yup] : 0 < 1+F.u)).mp H.hi
  rw [lt_sub_iff_add_lt,lt_div_iff₀ H.dp]
  linarith only [hd,hr]

theorem longer {v w : ℝ} (h : v < w) : F.len v < F.len w :=
  div_lt_div_of_pos_right (sub_lt_sub_right h _) H.ap

theorem len_pos {v : ℝ} (hv : F.u ≤ v) : 0 < F.len v :=
  ((zero_lt_one.trans H.yup).trans H.uy).trans_le (hv.trans (H.x_length hv))

theorem first_fast : F.u < F.headRatio d θ := by
  apply lt_add_of_pos_right
  exact mul_pos H.fraction.1 (sub_pos.mpr (H.t_gt le_rfl))

theorem max_first : F.headRatio d θ ≤ F.t d 0 := by
  have ht : F.u < F.t d 0 := H.t_gt le_rfl
  unfold headRatio
  linarith only [mul_le_mul_of_nonneg_right H.fraction.2 (sub_nonneg.mpr ht.le)]

theorem ceiling (k : ℕ) : F.T d θ k ≤ (2-F.S d θ k)/d-1 := by
  cases k with
  | zero => rw [T_start]; exact H.max_first
  | succ k => exact (T_pos_index (Nat.succ_pos k)).le

theorem above {k : ℕ} (h : F.S d θ k ≤ F.σ) : F.u < F.T d θ k := by
  cases k with
  | zero => rw [T_start]; exact H.first_fast
  | succ k => rw [T_pos_index (Nat.succ_pos k)]; exact H.t_gt h

theorem follows {k : ℕ} (h : F.S d θ (k+1) < F.S d θ k) :
    F.T d θ k < F.T d θ (k+1) := by
  rw [T_pos_index (Nat.succ_pos k)]
  exact (H.ceiling k).trans_lt (sub_lt_sub_right
    (div_lt_div_of_pos_right (sub_lt_sub_left h _) H.dp) _)

theorem drop (j : ℕ) : F.a < F.S d θ j ∧ F.S d θ j ≤ F.σ ∧ F.S d θ (j+1) < F.S d θ j := by
  induction j with
  | zero =>
    rw [S_step,S,T_start]
    refine ⟨H.σp,le_rfl,?_⟩
    have hh := H.longer H.first_fast
    rw [← lt_sub_iff_add_lt', div_lt_iff₀ (H.ep.trans hh)]
    rw [← H.station]
    exact mul_lt_mul_of_pos_left hh (sub_pos.mpr H.σp)
  | succ j ih =>
    have hh := ih.2.2.trans_le ih.2.1
    have hj := H.len_pos (H.above ih.2.1).le
    have hl := H.longer (H.follows ih.2.2)
    have hp : 0 < F.S d θ j+F.x-1 := by linarith only [H.xp,H.ap,ih.1]
    refine ⟨?_,hh.le,?_⟩
    · rw [S_step]; exact lt_add_of_pos_right _ (div_pos hp hj)
    · rw [S_step]
      have e := S_step F d θ j
      refine lt_of_lt_of_eq (b := F.a+(F.S d θ j+F.x-1)/F.len (F.T d θ j)) ?_ e.symm
      apply add_lt_add_right
      exact (div_lt_div_of_pos_right (sub_lt_sub_right (add_lt_add_left ih.2.2 _) _) (hj.trans hl)).trans
        (div_lt_div_of_pos_left hp hj hl)

theorem sa (k : ℕ) : F.a < F.S d θ k := (H.drop k).1
theorem sp (k : ℕ) : 0 < F.S d θ k := H.ap.trans (H.sa k)
theorem su (k : ℕ) : F.S d θ k < 1 := (H.drop k).2.1.trans_lt H.σu
theorem ts (k : ℕ) : F.u < F.T d θ k := H.above (H.drop k).2.1
theorem tp (k : ℕ) : 1 < F.T d θ k := (H.yup.trans H.uy).trans (H.ts k)
theorem lp (k : ℕ) : 0 < F.len (F.T d θ k) := H.len_pos (H.ts k).le
theorem sep (k : ℕ) : F.T d θ k ≤ F.len (F.T d θ k) := H.x_length (H.ts k).le

end Drive
end Sumsets.Spectra.Three
