module

public import SpectrumBinaryClose

/-! Doubling for both coordinates without expanding the polynomial coefficients. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Binary
open Polynomial

variable {x y z t u v : A} {r s : ℝ} {k n m : ℕ}


@[expose] def left (z : A) (m : ℕ) := aeval z (G 587 1276 m)
@[expose] def right (z : A) (m : ℕ) := aeval z (J 587 1276 m)

theorem first (z : A) : left z 0 = 587 ∧ right z 0 = 1276 := by
  simp [left,right,J,G,column]

theorem advance (z : A) (m : ℕ) :
    left z (m+1) = right z m-left z m ∧
    right z (m+1) = (z-15)*left z m+(z+1)*right z m := by
  simp [left,right,G_next,J_next]

theorem start (h : ‖z‖ < 1) : Close (left z 1) 1 ∧ Close (right z 1) 1 := by
  obtain ⟨hl,hr⟩ := advance z 0
  rw [hl,hr,(first z).1,(first z).2]
  constructor
  · have hc := odd_close 344
    norm_num [Close] at hc ⊢
    exact hc
  rw [Close,norm_one,show (z-15)*587+(z+1)*1276-1 = z*1863-7530 by ring]
  apply sub_lt
  · have hb := nat_le 1863
    simp only [Nat.cast_ofNat] at hb
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hb) h
  have hb := half 3765
  norm_num at hb
  exact hb.trans_lt (by norm_num)

@[expose] def tr (z : A) : ℕ → A
  | 0 => z
  | j+1 => (tr z j)^2-2*(14-2*z)^(2^j)

@[expose] def Rec (z : A) (u : ℕ → A) : Prop :=
  ∀ i, u (i+2) = z*u (i+1)-(14-2*z)*u i

theorem columns (z : A) : Rec z (left z) ∧ Rec z (right z) := by
  constructor
  · intro i
    rw [(advance z (i+1)).1,(advance z i).1,(advance z i).2]
    ring
  intro i
  rw [(advance z (i+1)).2,(advance z i).1,(advance z i).2]
  ring

variable {f : ℕ → A}

theorem Rec.double (h : Rec z f) (k i : ℕ) :
    f (i+2*2^k) = tr z k * f (i+2^k) - (14-2*z)^(2^k)*f i := by
  induction k generalizing i with
  | zero => simpa only [tr,pow_zero,mul_one,pow_one] using h i
  | succ k ih =>
    have h₁ := ih (i+2^k)
    rw [show i+2^k+2^k = i+2*2^k by omega] at h₁
    have h₂ := ih (i+2*2^k)
    rw [show i+2*2^k+2^k = i+2^k+2*2^k by omega] at h₂
    rw [tr,pow_succ',show i+2*(2*2^k) = i+2*2^k+2*2^k by omega,h₂,h₁,ih i,pow_mul']
    ring

theorem Rec.step (h : Rec z f) (k : ℕ) :
    f (2^(k+1)) = tr z k * f (2^k) - (14-2*z)^(2^k)*f 0 := by
  simpa only [Nat.zero_add,pow_succ'] using h.double k 0

theorem Rec.at_zero (h : Rec 0 f) (m : ℕ) : f (2*m) = (-14)^m*f 0 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ,h,ih,pow_succ]; ring

end Sumsets.Spectra.IntegerFamily.Binary
