module

public import SpectrumTimes

/-! At a record of row i, the next record must arrive before the current height falls below its floor. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Many

variable {D : Data} {i j d t v w : ℝ} {m n : ℤ}

namespace Orbit
open Data
variable (A : Orbit D d)

@[expose] def marked (i : ℝ) (n : ℤ) := A.U i n ≤ A.T n-i
@[expose] def heightAt (i : ℝ) (n : ℤ) := A.U i n*A.time n
@[expose] def lengthAt (n : ℤ) := A.S n*A.time n

theorem next_height (hi : i ∈ D.I) (n : ℤ) :
    A.heightAt i (n+1) = max (A.heightAt i n) ((A.T n-i)*A.time n) := by
  unfold heightAt
  rw [step,mul_comm (A.time n),← mul_assoc,(A.scores i hi n).2,max_mul_of_nonneg _ _ (A.positive n).le]

theorem next_length (n : ℤ) :
    A.lengthAt (n+1) = A.lengthAt n + A.T n*A.time n - A.time n := by
  unfold lengthAt
  rw [step,mul_comm (A.time n),← mul_assoc,(A.cost n).2]
  ring

theorem mono_length : Monotone A.lengthAt := by
  apply monotone_int_of_le_succ
  intro n
  rw [next_length]
  linarith only [lt_mul_of_one_lt_left (A.positive n) (A.tall n)]

theorem event (hi : i ∈ D.I) (ha : 0 < D.a i) (m : ℤ) :
    ∃ n ≥ m, A.marked i n ∧ D.a i*A.time n ≤ A.heightAt i m := by
  by_contra! h
  have hu (k : ℕ) : A.heightAt i (m+k) ≤ A.heightAt i m := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ,← add_assoc,next_height _ hi]
      apply max_le ih
      have hh : ¬A.marked i (m+k) := fun hh => (h _ (by omega) hh).not_ge
        ((mul_le_mul_of_nonneg_right (A.low hi _) (A.positive _).le).trans ih)
      exact (mul_le_mul_of_nonneg_right (not_le.mp hh).le (A.positive _).le).trans ih
  obtain ⟨k,hk⟩ := A.soon m (A.heightAt i m/D.a i)
  rw [div_lt_iff₀ ha,mul_comm] at hk
  exact hk.not_ge ((mul_le_mul_of_nonneg_right (A.low hi _) (A.positive _).le).trans (hu k))

theorem mark_bound (hi : i ∈ D.I) (hn : A.marked i n) :
    D.a i*A.T n ≤ A.T n-i := by
  have h : A.U i (n+1)*A.L n = A.T n-i := by
    rw [(A.scores i hi n).2,max_eq_right hn]
  exact (mul_le_mul (A.low hi (n+1)) (A.length n) (A.tp n).le
    (A.nonneg hi (n+1))).trans_eq h

theorem later (hi : i ∈ D.I) (ha : 0 < D.a i) (hn : A.marked i n) :
    ∃ m, A.marked i m ∧ D.a i*(A.S n+A.T n-1) ≤ A.S m*(A.T n-i) := by
  obtain ⟨m,hm,hh,ht⟩ := A.event hi ha (n+1)
  rw [next_height _ hi,heightAt,max_eq_right (mul_le_mul_of_nonneg_right hn (A.positive n).le)] at ht
  have hl := A.mono_length hm
  rw [next_length,lengthAt,lengthAt] at hl
  refine ⟨m,hh,le_of_mul_le_mul_right ?_ (A.positive n)⟩
  linarith only [mul_le_mul_of_nonneg_left ht (A.nn m),mul_le_mul_of_nonneg_left hl ha.le]

end Orbit
end Sumsets.Spectra.Many
