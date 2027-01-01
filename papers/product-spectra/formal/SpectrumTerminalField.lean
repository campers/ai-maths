module

public import SpectrumChooseEigen

/-! The terminal cost lies in the field of the dimension. No extra quadratic extension for this cost is required. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {N m : ℕ} {a b r c : ℚ} {s x y z : ℝ}

open Polynomial IntermediateField

theorem eval_step (a b : ℚ) (z : ℝ) (m : ℕ) :
    aeval z (G a b (m+1)) = aeval z (J a b m) - aeval z (G a b m) ∧
    aeval z (J a b (m+1)) =
      (z-15)*aeval z (G a b m)+(z+1)*aeval z (J a b m) := by
  simp [G_next,J_next]

theorem column_ne (hz : z < 7) (m : ℕ) :
    aeval z (J 587 1276 m) = 0 → aeval z (G 587 1276 m) ≠ 0 := by
  induction m with
  | zero => norm_num [J,column]
  | succ m ih =>
    obtain ⟨hp,hq⟩ := eval_step 587 1276 z m
    rw [hp,hq]
    intro hj hg
    have ht := sub_eq_zero.mp hg
    rw [ht] at hj
    have hh : aeval z (G 587 1276 m) = 0 := by
      apply (mul_eq_zero.mp (show (2*z-14)*aeval z (G 587 1276 m) = 0 by
        linarith only [hj])).resolve_left
      linarith only [hz]
    exact ih (ht.trans hh) hh

theorem column_pos (hz : 9/2 < z) (m : ℕ) :
    0 ≤ aeval z (G 1 8 m) ∧ 0 < aeval z (J 1 8 m) ∧
    3*aeval z (G 1 8 m) ≤ aeval z (J 1 8 m) := by
  induction m with
  | zero => norm_num [J,G,column]
  | succ m ih =>
    obtain ⟨hp,hq⟩ := eval_step 1 8 z m
    rw [hp,hq]
    obtain ⟨hg,hj,hb⟩ := ih
    have hv := mul_lt_mul_of_pos_right hz (add_pos_of_nonneg_of_pos hg hj)
    exact ⟨by linarith only [hg,hb],by linarith only [hb,hg,hj,hv],by linarith only [hb,hv]⟩

theorem Root.terminal_field (H : Root N m a b r c s) :
    s ∈ ℚ⟮variableZ (dim N)⟯ := by
  let z := variableZ (dim N)
  have hv := H.value
  unfold form at hv
  have hj : aeval z (J a b m) ≠ 0 := by
    obtain ⟨hl,hu⟩ := var_bounds H.rate
    rcases H.branch with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · intro h
      apply column_ne hu m h
      dsimp only [z] at h
      rw [h] at hv
      norm_num at hv
      linarith only [hv]
    exact (column_pos hl m).2.1.ne'
  refine (mem_adjoin_simple_iff ℚ s).2 ⟨C 2*(G a b m+C r),J a b m,(eq_div_iff hj).2 ?_⟩
  simp [z]
  linarith only [hv]

end Sumsets.Spectra.IntegerFamily
