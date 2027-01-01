module

public import SpectrumAllQuestion

/-! Bounds on the whole closed parameter interval, before imposing the hypotheses of Lemma 7. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.AllDegrees
open Polynomial Sumsets.Spectra.Three Sumsets.Spectra.Three.Family

variable {d : ℝ} {n : ℕ}


@[expose] def domain := Icc first.low first.D
@[expose] def height (n : ℕ) (d : ℝ) := (first.t d n-first.z)/first.R d n
@[expose] def mass (n : ℕ) (d : ℝ) := height n d * first.P d n

theorem ends : first.low < first.D := by norm_num [first,low,Family.D]
theorem left_end : first.low ∈ domain := left_mem_Icc.mpr ends.le
theorem right_end : first.D ∈ domain := right_mem_Icc.mpr ends.le

theorem positive_d (h : d ∈ domain) : 0 < d :=
  lt_of_lt_of_le (by norm_num [first,low]) h.1
theorem small_d (h : d ∈ domain) : d < 1 :=
  lt_of_le_of_lt h.2 (by norm_num [first,Family.D])

theorem t_lower (h : d ∈ domain) (hs : first.s d n ≤ 53/60) :
    99/46 ≤ first.t d n := by
  have hi : d ≤ 1541/4350 := h.2.trans (by norm_num [first,Family.D])
  rw [t,le_sub_iff_add_le,le_div_iff₀ (positive_d h)]
  linarith only [hi,hs]

theorem time_eq (d : ℝ) (n : ℕ) :
    first.len (first.t d n) = 2*(first.t d n-1) := by
  change (_ - 1)/(1/2) = _
  ring

theorem closed_step (d : ℝ) (n : ℕ) :
    first.s d (n+1) = 1/2+first.s d n/(2*(first.t d n-1)) := by
  rw [← time_eq,s]
  change 1/2+(first.s d n+1-1)/first.len (first.t d n) = _
  rw [add_sub_cancel_right]

theorem strip_s (h : d ∈ domain) (n : ℕ) : 1/2 ≤ first.s d n ∧ first.s d n ≤ 53/60 := by
  induction n with
  | zero => norm_num [s,first]
  | succ k ih =>
    have ht := t_lower h ih.2
    have hp : 0 < 2*(first.t d k-1) := by linarith only [ht]
    rw [closed_step]
    refine ⟨le_add_of_nonneg_right (div_nonneg (by linarith only [ih.1]) hp.le),?_⟩
    rw [← le_sub_iff_add_le',div_le_iff₀ hp]
    linarith only [ih.2,ht]

theorem strip_t (h : d ∈ domain) (n : ℕ) : 2 < first.t d n :=
  lt_of_lt_of_le (by norm_num) (t_lower h (strip_s h n).2)

theorem strip_p (h : d ∈ domain) (n : ℕ) : 2^n ≤ first.P d n := by
  induction n with
  | zero => simp [P]
  | succ k ih =>
    rw [P,time_eq,pow_succ]
    exact mul_le_mul ih (by linarith only [strip_t h k]) (by norm_num)
      (le_trans (by positivity) ih)

theorem strip_two (h : d ∈ domain) (hn : 1 ≤ n) : 2 ≤ first.P d n :=
  (le_self_pow₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.ne_of_gt hn)).trans (strip_p h n)

theorem strip_r (h : d ∈ domain) (n : ℕ) : 2 < first.R d n ∧
    first.R d n ≤ 2*first.t d n-1 := by
  have ht := strip_t h n
  obtain ⟨hl,hu⟩ := strip_s h n
  have hp : 0 < first.s d n := by linarith only [hl]
  unfold R
  constructor
  · rw [← sub_lt_iff_lt_add',lt_div_iff₀ hp]
    linarith only [ht,hu]
  rw [← le_sub_iff_add_le',div_le_iff₀ hp]
  nlinarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ first.t d n-1 by linarith only [ht])]

end Sumsets.Spectra.AllDegrees
