module

public import SpectrumInvariant

/-! A single contraction charges the cost of a maximal first score. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Many

variable {D : Data} {i j d t v w : ℝ}

open Data

namespace Data

theorem supply (hi : i ∈ D.I) : D.a i*D.W ≤ D.W-i :=
  (le_div_iff₀ D.wp).mp (bound hi)

theorem sep (hi : i ∈ D.I) (ha : 0 < D.a i) (hh : D.a i*t ≤ t-i) : i+D.a i < t := by
  have h₁ : 1 < t := by
    apply lt_of_mul_lt_mul_right _ (sub_pos.mpr (small hi)).le
    linarith only [hh,one hi,ha]
  linarith only [hh,mul_lt_mul_of_pos_left h₁ ha]

theorem balance (D : Data) :
    D.base*(D.W-D.x-D.a D.x) = D.a D.x*(D.W-1) :=
  div_mul_cancel₀ _ (by linarith only [sep D.mem D.ap (supply D.mem)])

theorem exceeds (D : Data) : D.a D.x < D.base := by
  have hp := sep D.mem D.ap (supply D.mem)
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ D.W-D.x-D.a D.x by linarith only [hp])
  rw [D.balance]
  exact mul_lt_mul_of_pos_left (by linarith only [D.start,D.ap]) D.ap

theorem bp (D : Data) : 0 < D.base := D.ap.trans D.exceeds
theorem ceiling (D : Data) : D.base ≤ 1 := by
  have hp := sep D.mem D.ap (supply D.mem)
  apply le_of_mul_le_mul_right _ (show 0 < D.W-D.x-D.a D.x by linarith only [hp])
  linarith only [D.balance,supply D.mem]

theorem equiv (D : Data) :
    D.base*D.M D.x = (D.base+D.W-1)/D.W*D.a D.x := by
  apply mul_right_cancel₀ D.wp.ne'
  rw [mul_assoc,mul_comm (M _ _) _,D.id_m,mul_right_comm _ (D.a _),div_mul_cancel₀ _ D.wp.ne']
  linarith only [D.balance]

end Data

namespace Orbit

/-- One inequality accounts for both the cost floor and the cost of replacing a discarded prefix. -/
theorem paid (A : Orbit D d) (m : ℤ) : D.base*A.U D.x m ≤ D.a D.x*A.S m := by
  apply sub_nonpos.mp
  apply A.invariant (fun n => D.base*A.U D.x n-D.a D.x*A.S n) D.base
    (fun n => (sub_le_self _ (mul_nonneg D.ap.le (A.nn n))).trans
      (mul_le_of_le_one_right D.bp.le (A.up D.mem n))) _ m
  intro n
  have h : D.base*(A.T n-D.x-D.a D.x) ≤ D.a D.x*(A.T n-1) := by
    linarith only [D.balance,mul_nonneg (sub_nonneg.mpr D.exceeds.le) (sub_nonneg.mpr (A.cap n))]
  rw [sub_mul,mul_assoc,mul_assoc,(A.cost n).2,(A.scores _ D.mem n).2,
    mul_max_of_nonneg _ _ D.bp.le,sub_le_iff_le_add]
  apply max_le
  · linarith only [le_max_left (D.base*A.U D.x n-D.a D.x*A.S n) 0,
      mul_pos D.ap (sub_pos.mpr (A.tall n))]
  linarith only [le_max_left (D.base*A.U D.x n-D.a D.x*A.S n) 0,h,
    mul_le_mul_of_nonneg_left (A.low D.mem n) D.bp.le]

theorem basal (A : Orbit D d) (n : ℤ) : D.base ≤ A.S n := by
  apply le_of_mul_le_mul_left _ D.ap
  linarith only [A.paid n,mul_le_mul_of_nonneg_left (A.low D.mem n) D.bp.le]

end Orbit

end Sumsets.Spectra.Many
