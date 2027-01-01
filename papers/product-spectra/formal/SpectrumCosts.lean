module

public import SpectrumGap
public import SpectrumPlan

/-! The accumulated cost pays for the fixed loss in counting children at every scale. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra
open Sumsets.Node Sumsets.MulGrid

variable {T L S U : ℕ → ℝ} {l M x d z W D : ℝ}

theorem RangeBounds.low (h : RangeBounds T L l M) (n : ℕ) : 1 < T n :=
  h.1.trans_le (h.2 n).1
theorem RangeBounds.grow (h : RangeBounds T L l M) (n : ℕ) : 1 < L n :=
  (h.low n).trans_le (h.2 n).2.1
theorem RangeBounds.pos (h : RangeBounds T L l M) (n : ℕ) : 0 < L n :=
  zero_lt_one.trans (h.grow n)
theorem RangeBounds.upper (h : RangeBounds T L l M) : l ≤ M :=
  (h.2 0).1.trans ((h.2 0).2.1.trans (h.2 0).2.2)

theorem Costs.bounds (h : Costs T L S) (r : RangeBounds T L l M) (n : ℕ) :
    S n ∈ Icc (0:ℝ) 1 := by
  induction n with
  | zero => exact h.1
  | succ n ih =>
    constructor
    · apply le_of_mul_le_mul_right _ (r.pos n)
      rw [h.2]
      linarith only [r.low n,ih.1]
    · apply le_of_mul_le_mul_right _ (r.pos n)
      rw [h.2]
      linarith only [(r.2 n).2.1,ih.2]

theorem Costs.floor (h : Costs T L S) (r : RangeBounds T L l M) (n : ℕ) :
    (l-1)/M ≤ S (n+1) := by
  have hM := (r.pos n).trans_le (r.2 n).2.2
  rw [div_le_iff₀ hM]
  apply le_trans _ (mul_le_mul_of_nonneg_left (r.2 n).2.2 (h.bounds r (n+1)).1)
  rw [h.2]
  linarith only [(h.bounds r n).1,(r.2 n).1]

theorem Scores.bounds (h : Scores T L U x) (r : RangeBounds T L l M) (hx : 1 ≤ x) (n : ℕ) :
    U n ∈ Icc (0:ℝ) 1 := by
  induction n with
  | zero => exact h.1
  | succ n ih =>
    constructor
    · apply le_of_mul_le_mul_right _ (r.pos n)
      rw [h.2,zero_mul]
      exact ih.1.trans (le_max_left _ _)
    · apply le_of_mul_le_mul_right _ (r.pos n)
      rw [h.2,one_mul]
      exact max_le (ih.2.trans (r.grow n).le) (by linarith only [hx,(r.2 n).2.1])

namespace Cut
variable {c e : Node}

theorem advance (r : RangeBounds T L l M) (h : Costs T L S) (n : ℕ)
    (he : Leg c e (T n) (L n) D) :
    c.Q^(2-S n) ≤ e.Q^(2-S (n+1)) := by
  have hs : 0 ≤ 2-S (n+1) := by linarith only [(h.bounds r (n+1)).2]
  apply le_trans _ (Real.rpow_le_rpow (Real.rpow_nonneg c.positive.le _) he.lo hs)
  rw [← Real.rpow_mul c.positive.le]
  apply Real.rpow_le_rpow_of_exponent_le c.one
  linarith only [h.2 n,(r.2 n).2.1,r.low n]

theorem allowance_gain (r : RangeBounds T L l M) (h : Costs T L S)
    (hD : 1 ≤ D) (hη : 262144 ≤ D^((l-1)/M)) (n : ℕ)
    (s : Family c (T n) (L n) D) (i : Fin s.N) :
    2*(s.nodes i).Q^(2-S (n+1)) ≤ (s.N:ℝ)*c.Q^(2-S n) := by
  have hc := c.positive
  have hp := zero_lt_one.trans_le hD
  have hw := (s.nodes i).positive
  have hs : 0 ≤ 2-S (n+1) := by linarith only [(h.bounds r (n+1)).2]
  have hd : 262144 ≤ D^(S (n+1)) :=
    hη.trans (Real.rpow_le_rpow_of_exponent_le hD (h.floor r n))
  apply le_trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hw.le (s.step i).hi hs) (by norm_num : (0:ℝ) ≤ 2))
  apply le_trans _ (mul_le_mul_of_nonneg_right s.count (by positivity))
  rw [Real.mul_rpow hp.le (by positivity), ← Real.rpow_mul hc.le, mul_pow,
    ← Real.rpow_mul_natCast hc.le,
    show L n*(2-S (n+1)) = L n*2-(T n+1)+(2-S n) by linarith only [h.2 n],
    Real.rpow_add hc, Real.rpow_sub hc, Real.rpow_sub hp, Real.rpow_two]
  push_cast
  field_simp
  linarith only [hd]

end Cut
end Sumsets.Spectra
