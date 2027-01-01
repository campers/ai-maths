module

public import SpectrumParameter

/-! Continuity and endpoint values that place a level of c times the elapsed time strictly inside the parameter range. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.AllDegrees
open Polynomial Sumsets.Spectra.Three Sumsets.Spectra.Three.Family

variable {d : ℝ}


theorem strip_sp (h : d ∈ domain) (n : ℕ) : 0 < first.s d n :=
  lt_of_lt_of_le (by norm_num) (strip_s h n).1

theorem strip_rp (h : d ∈ domain) (n : ℕ) : 0 < first.R d n :=
  lt_trans (by norm_num) (strip_r h n).1

theorem strip_pp (h : d ∈ domain) (n : ℕ) : 0 < first.P d n :=
  lt_of_lt_of_le (by positivity) (strip_p h n)

theorem cont_s (n : ℕ) : ContinuousOn (fun d => first.s d n) domain := by
  induction n with
  | zero => simp only [s]; exact continuousOn_const
  | succ k ih =>
    have ht : ContinuousOn (fun d => first.t d k) domain :=
      ((continuousOn_const.sub ih).div continuousOn_id
        fun _ h => (positive_d h).ne').sub continuousOn_const
    simp only [closed_step]
    exact continuousOn_const.add (ih.div (continuousOn_const.mul (ht.sub continuousOn_const))
      (fun _ h => (show 0 < 2*(first.t _ k-1) by linarith only [strip_t h k]).ne'))

theorem cont_t (n : ℕ) : ContinuousOn (fun d => first.t d n) domain :=
  ((continuousOn_const.sub (cont_s n)).div continuousOn_id
    fun _ h => (positive_d h).ne').sub continuousOn_const

theorem cont_p (n : ℕ) : ContinuousOn (fun d => first.P d n) domain := by
  induction n with
  | zero => simp only [P]; exact continuousOn_const
  | succ k ih =>
    simp only [P,time_eq]
    exact ih.mul (continuousOn_const.mul ((cont_t k).sub continuousOn_const))

theorem cont_r (n : ℕ) : ContinuousOn (fun d => first.R d n) domain :=
  continuousOn_const.add (((cont_t n).sub continuousOn_const).div (cont_s n)
    fun _ h => (strip_sp h n).ne')

theorem cont_height (n : ℕ) : ContinuousOn (height n) domain :=
  ((cont_t n).sub continuousOn_const).div (cont_r n) fun _ h => (strip_rp h n).ne'

theorem cont_mass (n : ℕ) : ContinuousOn (mass n) domain :=
  (cont_height n).mul (cont_p n)

theorem endpoint_D (n : ℕ) : first.s first.D n = 53/60 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [closed_step,t,ih]
    norm_num [first,Family.D]

theorem right_mass (n : ℕ) : mass n first.D < 0 := by
  refine mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (sub_neg.mpr ?_)
    (strip_rp right_end n)) (strip_pp right_end n)
  rw [t,endpoint_D]
  norm_num [first,Family.D]

theorem left_ratio (n : ℕ) : 9/4+1/40 < first.t first.low (n+1) := by
  induction n with
  | zero =>
    rw [t,closed_step,t,s]
    norm_num [first,low]
  | succ k ih =>
    have ht : 0 < 2*(first.t first.low (k+1)-1) := by linarith only [ih]
    have hs : first.s first.low (k+1+1) ≤ 64/75 := by
      rw [closed_step,← le_sub_iff_add_le',div_le_iff₀ ht]
      linarith only [ih,(strip_s left_end (k+1)).2]
    rw [t,lt_sub_iff_add_lt,lt_div_iff₀ (positive_d left_end)]
    linarith only [hs,show first.low = 67/195 by norm_num [first,low]]

end Sumsets.Spectra.AllDegrees
