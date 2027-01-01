module

public import SpectrumBase

/-! Visit time is one. Consecutive record starts differ by the total multiplier. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Many

variable {D : Data} {i j d t v w : ℝ} {m n : ℤ}

namespace Orbit
open Data
variable (A : Orbit D d)

def future : ℕ → ℝ
  | 0 => 1
  | n+1 => future n*A.L n

def past : ℕ → ℝ
  | 0 => 1
  | n+1 => past n / A.L (- (n:ℤ) - 1)

def time (n : ℤ) : ℝ := if n < 0 then A.past (-n).toNat else A.future n.toNat

theorem at_zero : A.time 0 = 1 := by simp [time,future]

theorem forward (n : ℕ) : A.time n = A.future n := by simp [time]
theorem backward (n : ℕ) : A.time (- (n:ℤ)) = A.past n := by
  cases n <;> simp [time,future,past]
  omega

theorem step (n : ℤ) : A.time (n+1) = A.time n*A.L n := by
  induction n using Int.induction_on with
  | zero => norm_num [time,future]
  | succ n _ =>
    rw [← Nat.cast_succ,← Nat.cast_succ,A.forward,A.forward,future]
  | pred n _ =>
    rw [sub_add_cancel,A.backward,show -(n:ℤ)-1 = -((n+1:ℕ):ℤ) by omega,A.backward,past,
      show -((n+1:ℕ):ℤ) = -(n:ℤ)-1 by omega,div_mul_cancel₀ _ (A.lp _).ne']

theorem positive (n : ℤ) : 0 < A.time n := by
  induction n using Int.induction_on with
  | zero => rw [at_zero];exact one_pos
  | succ n ih => rw [A.step]; exact mul_pos ih (A.lp _)
  | pred n ih =>
    have h := A.step (-(n:ℤ)-1)
    rw [sub_add_cancel] at h
    exact pos_of_mul_pos_left (h ▸ ih) (A.lp _).le

theorem expands (n : ℤ) : A.time n * D.growth ≤ A.time (n+1) := by
  rw [A.step]
  exact mul_le_mul_of_nonneg_left ((A.growth_le n).trans (A.length n)) (A.positive n).le

theorem factor (n : ℤ) (k : ℕ) : A.time n * D.growth^k ≤ A.time (n+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ,← add_assoc,pow_succ,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right ih (zero_le_one.trans D.gt.le)).trans (A.expands _)

theorem strict : StrictMono A.time := by
  refine strictMono_int_of_lt_succ fun n => ?_
  exact (lt_mul_of_one_lt_right (A.positive n) D.gt).trans_le (A.expands _)

theorem soon (i : ℤ) (w : ℝ) : ∃ k : ℕ, w < A.time (i+k) := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (w/A.time i) D.gt
  rw [div_lt_iff₀ (A.positive _),mul_comm] at hk
  exact ⟨k,hk.trans_le (A.factor i k)⟩

theorem early (hv : 0 < v) : ∃ k : ℕ, A.time (-(k:ℤ)) < v := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1/v) D.gt
  have h := A.factor (-(k:ℤ)) k
  rw [neg_add_cancel,A.at_zero] at h
  rw [div_lt_iff₀ hv,mul_comm] at hk
  exact ⟨k,lt_of_mul_lt_mul_right (h.trans_lt hk) (pow_nonneg (zero_le_one.trans D.gt.le) _)⟩

end Orbit
end Sumsets.Spectra.Many
