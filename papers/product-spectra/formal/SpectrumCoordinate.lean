module

public import SpectrumContinuous

/-! The fractional change of variable, one recursion step and the two relations of (18). -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.AllDegrees
open Polynomial Sumsets.Spectra.Three Sumsets.Spectra.Three.Family

variable {d : ℝ}


@[expose] def coord (d : ℝ) := d/(1-d)
@[expose] def gap (d : ℝ) (n : ℕ) := 2-first.s d n-coord d*first.s d n

theorem coord_pos (h : d ∈ domain) : 0 < coord d :=
  div_pos (positive_d h) (sub_pos.mpr (small_d h))

theorem coord_id (h : d ∈ domain) : coord d*(1-d) = d :=
  div_mul_cancel₀ _ (sub_pos.mpr (small_d h)).ne'

theorem recover (h : d ∈ domain) : coord d / (1+coord d) = d := by
  rw [div_eq_iff (by linarith only [coord_pos h] : 1+coord d ≠ 0)]
  linarith only [coord_id h]

theorem cost_eq (h : d ∈ domain) (n : ℕ) :
    d*(1+first.t d n) = 2-first.s d n := by
  rw [t,add_sub_cancel,mul_div_cancel₀ _ (positive_d h).ne']

theorem gap_eq (h : d ∈ domain) (n : ℕ) :
    gap d n*(1-d) = d*(first.t d n-1) := by
  unfold gap
  linarith only [cost_eq h n,congrArg (first.s d n * ·) (coord_id h)]

theorem gap_pos (h : d ∈ domain) (n : ℕ) : 0 < gap d n := by
  apply pos_of_mul_pos_left _ (sub_nonneg.mpr (small_d h).le)
  rw [gap_eq h]
  exact mul_pos (positive_d h) (by linarith only [strip_t h n])

theorem recursion (h : d ∈ domain) (n : ℕ) :
    first.s d (n+1) * (2*gap d n) = 2-first.s d n := by
  have ht : 0 < 2*(first.t d n-1) := by linarith only [strip_t h n]
  have hs := (eq_div_iff ht.ne').mp (show first.s d (n+1) - 1/2 =
      first.s d n/(2*(first.t d n-1)) by rw [closed_step,add_sub_cancel_left])
  apply mul_right_cancel₀ (sub_pos.mpr (small_d h)).ne'
  rw [mul_assoc,mul_assoc, gap_eq h]
  linarith only [congrArg (d * ·) hs, cost_eq h n]

theorem clock (h : d ∈ domain) (n : ℕ) :
    first.R d n * (coord d*first.s d n) = 2-first.s d n := by
  have hs := (eq_div_iff (strip_sp h n).ne').mp (show first.R d n-1 =
    (first.t d n-1)/first.s d n by rw [R,add_sub_cancel_left])
  apply mul_right_cancel₀ (sub_pos.mpr (small_d h)).ne'
  linarith only [congrArg (d * ·) hs,cost_eq h n,
    congrArg (fun x => first.R d n * first.s d n * x) (coord_id h)]

theorem target (h : d ∈ domain) (n : ℕ) :
    height n d * (2-first.s d n) = first.s d n *
      ((1+coord d)*(2-first.s d n)-13/4*coord d) := by
  have he : height n d * first.R d n = first.t d n-9/4 :=
    div_mul_cancel₀ _ (strip_rp h n).ne'
  have hx : coord d * (1+first.t d n) = (1+coord d)*(2-first.s d n) := by
    rw [← cost_eq h]
    linarith only [congrArg (fun x => x*(1+first.t d n)) (coord_id h)]
  rw [← hx,← clock h n]
  linarith only [congrArg (fun z => z*(coord d*first.s d n)) he]

end Sumsets.Spectra.AllDegrees
