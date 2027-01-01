module

public import SpectrumStop

/-! Locate the cut before a visit and pay for the replacement by a single maximal jump. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Many

variable {D : Data} {i j d t v w : ℝ} {m n : ℤ}

namespace Orbit
open Data
variable (A : Orbit D d)

@[expose] def endAt (n : ℤ) := A.T n*A.time n

theorem start_end (n : ℤ) : A.time n < A.endAt n :=
  lt_mul_of_one_lt_left (A.positive n) (A.tall n)

theorem end_start (n : ℤ) : A.endAt n ≤ A.time (n+1) := by
  rw [endAt,A.step,mul_comm (A.time n)]
  exact mul_le_mul_of_nonneg_right (A.length n) (A.positive _).le

theorem ordered : Monotone A.endAt := by
  apply monotone_int_of_le_succ
  intro n
  exact (A.end_start n).trans (A.start_end _).le

theorem truncate (hj : j ∈ D.I) (ha : 0 < D.a j) :
    ∃ k : ℕ, A.endAt (-(k:ℤ)-1) ≤ cut D j ∧ cut D j ≤ A.endAt (-(k:ℤ)) := by
  classical
  have h : ∃ k : ℕ, A.endAt (-(k:ℤ)-1) ≤ cut D j := by
    obtain ⟨k,hk⟩ := A.early (cut_pos hj ha)
    refine ⟨k,(A.end_start _).trans ?_⟩
    rw [sub_add_cancel]
    exact hk.le
  refine ⟨Nat.find h,Nat.find_spec h,?_⟩
  by_cases he : Nat.find h = 0
  · rw [he,Nat.cast_zero,neg_zero]
    exact (cut_le hj).trans (A.at_zero.symm.le.trans (A.start_end _).le)
  have hh := Nat.find_min h (show Nat.find h-1 < Nat.find h by omega)
  rw [show -((Nat.find h-1:ℕ):ℤ)-1 = -(Nat.find h:ℤ) by omega] at hh
  exact (not_le.mp hh).le

/-- The discarded height in the first row determines the replacement time. -/
@[expose] def reset (n : ℤ) := A.heightAt D.x n/D.M D.x

theorem reset_pos (n : ℤ) : 0 < A.reset n :=
  div_pos (mul_pos (D.ap.trans_le (A.low D.mem n)) (A.positive n)) (mp D.mem)

theorem reset_bound (n : ℤ) : A.reset n ≤ A.time n :=
  (div_le_iff₀ (mp D.mem)).mpr (by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right (A.height D.mem _) (A.positive _).le)

theorem reset_end (n : ℤ) : A.reset (n+1) ≤ A.endAt n := by
  rw [reset,div_le_iff₀ (mp D.mem),next_height _ D.mem]
  apply max_le
  · unfold heightAt
    rw [mul_comm (A.endAt _)]
    exact mul_le_mul (A.height D.mem _) (A.start_end n).le (A.positive n).le (mp D.mem).le
  rw [endAt,mul_comm _ (D.M D.x),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (A.height_end D.mem _) (A.positive n).le

theorem replacement (n : ℤ) :
    (D.base+D.W-1)/D.W*A.reset n ≤ A.lengthAt n := by
  rw [reset,← mul_div_assoc,div_le_iff₀ (mp D.mem),heightAt,lengthAt]
  apply le_of_mul_le_mul_right _ D.ap
  linarith only [mul_le_mul_of_nonneg_right (A.paid n) (mul_nonneg (mp D.mem).le (A.positive n).le),
    congrArg (· * (A.U D.x n*A.time n)) D.equiv]

theorem raised (hi : i ∈ D.I) (n : ℤ) : A.heightAt i n ≤ D.M i*A.reset n := by
  rw [reset,← mul_div_assoc,le_div_iff₀ (mp D.mem),heightAt,heightAt]
  linarith only [mul_le_mul_of_nonneg_right (A.compare hi n) (A.positive n).le]

end Orbit
end Sumsets.Spectra.Many
