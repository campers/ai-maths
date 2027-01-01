module

public import SpectrumRecords

/-! Clip the reciprocal error at the next denominator. This changes the score by a factor at most two. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Record
open Sumsets.Back Sumsets.MulGrid Sumsets.Spectra.Cut Sumsets.Spectra.History

variable {z x y a b d l X A W : ℝ} {p : ℕ → ℚ} {q r : ℚ} {Y T L S U : ℕ → ℝ}

theorem exp_le {u v r : ℝ} (hr : 1 < r) (h : r^u ≤ r^v) : u ≤ v :=
  le_of_not_gt fun he => h.not_gt (Real.rpow_lt_rpow_of_exponent_lt hr he)

@[expose] def exponent (u v : ℝ) := Real.log v / Real.log u

theorem power {u v : ℝ} (hu : 1 < u) (hv : 0 < v) : u^exponent u v = v := by
  rw [exponent,Real.rpow_def_of_pos (zero_lt_one.trans hu),
    mul_div_cancel₀ _ (Real.log_pos hu).ne',Real.exp_log hv]

@[expose] def peak (z : ℝ) (q r : ℚ) := min (1/(|z-(q:ℝ)| *Q q)) (Q r)

@[expose] def ratio (z : ℝ) (p : ℕ → ℚ) (i : ℕ) :=
  exponent (Q (p i)) (peak z (p i) (p (i+1)))

@[expose] def total (p : ℕ → ℚ) (i : ℕ) := exponent (Q (p i)) (Q (p (i+1)))

namespace Run
variable (h : Run z x p)
include h

theorem base (i : ℕ) : 1 < Q (p i) := h.big.trans_le (h.mono.monotone (Nat.zero_le _))

theorem grows (i : ℕ) : Q (p i) < Q (p (i+1)) := h.mono (Nat.lt_succ_self i)

theorem diverges : Tendsto (fun i => Q (p i)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (show Tendsto (fun i => (p i).den) atTop atTop from
    StrictMono.tendsto_atTop (fun _ _ hij => Nat.cast_lt.mp (h.mono hij)))

theorem exact_total (i : ℕ) : Q (p i)^total p i = Q (p (i+1)) :=
  power (h.base i) (pos _)

theorem exact_ratio (i : ℕ) : Q (p i)^ratio z p i = peak z (p i) (p (i+1)) := by
  have hz := abs_pos.mpr (sub_ne_zero.mpr (h.irr.ne_rat (p i)))
  exact power (h.base i) (lt_min (one_div_pos.mpr (mul_pos hz (pos _))) (pos _))

theorem clipped (i : ℕ) : ratio z p i ≤ total p i :=
  exp_le (h.base i) (by rw [h.exact_total,h.exact_ratio];exact min_le_right _ _)

theorem value (i : ℕ) :
    1/(2*Q (p i)^(ratio z p i+1)) ≤ |z-(p i:ℝ)| ∧
    |z-(p i:ℝ)| ≤ 1/Q (p i)^(ratio z p i+1) := by
  have hi : 0 < Q (p i) := pos _
  have hj : 0 < Q (p (i+1)) := pos _
  have he := abs_pos.mpr (sub_ne_zero.mpr (h.irr.ne_rat (p i)))
  have hdec : |z-(p (i+1):ℝ)| ≤ |z-(p i:ℝ)| := by
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hj (1+x))
    exact (h.min (i+1) (p i) ((h.grows i).trans (h.grows (i+1)))).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hi.le (h.grows i).le
        (by linarith only [h.arg])) (abs_nonneg _))
  have hg : 1/(Q (p (i+1))*Q (p i)) ≤ |(p (i+1):ℝ)-(p i:ℝ)| := by
    rw [rep,rep]
    apply Cover.gap hj hi
    rw [← rep,← rep]
    intro hh
    exact (h.grows i).ne' (congrArg Q (Rat.cast_injective hh))
  have ht := abs_sub_le (p (i+1):ℝ) z (p i:ℝ)
  rw [abs_sub_comm _ z] at ht
  have ha : 1 ≤ 2*|z-(p i:ℝ)| *(Q (p (i+1))*Q (p i)) :=
    (div_le_iff₀ (by positivity)).mp (by linarith only [hg,ht,hdec])
  rw [Real.rpow_add_one hi.ne',h.exact_ratio,peak]
  rcases le_total (1/(|z-(p i:ℝ)| *Q (p i))) (Q (p (i+1))) with hl|hl
  · rw [min_eq_left hl]
    constructor <;> field_simp <;> linarith
  rw [min_eq_right hl]
  rw [le_div_iff₀ (by positivity)] at hl
  constructor <;> field_simp <;> linarith only [ha,hl]

theorem current (i : ℕ) (y : ℝ) :
    1/(2*Q (p i)^(ratio z p i-y)) ≤ loss z y (p i) := by
  have hi : 0 < Q (p i) := pos _
  apply le_trans _ (mul_le_mul_of_nonneg_right (h.value i).1
    (Real.rpow_nonneg hi.le (1+y)))
  rw [Real.rpow_sub hi,Real.rpow_add_one hi.ne',add_comm 1 y, Real.rpow_add_one hi.ne']
  exact le_of_eq (by field_simp)

theorem follows {i : ℕ} (hq : Q q < Q (p (i+1))) :
    1/(2*Q (p i)^(ratio z p i-x)) ≤ loss z x q :=
  (h.current i x).trans (h.min i q hq)

end Run
end Sumsets.Spectra.Record
