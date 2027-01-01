module

public import SpectrumBinaryRadius

/-! Up to the last doubling both columns and the trace have a unique term of largest norm. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Binary
open Polynomial

variable {x y z t u v : A} {r s : ℝ} {k n m : ℕ}


variable {f : ℕ → A}

theorem lift_step (g : Rec z f) (h₀ : ‖f 0‖ ≤ 1) (hu : ‖z‖ < 1)
    (ht : Close (tr z k) (z^(2^k))) (hf : Close (f (2^k)) (z^(2^k-1)))
    (hs : (1/2:ℝ)^(2^k) < ‖z‖^(2*2^k-1)) :
    Close (f (2^(k+1))) (z^(2^(k+1)-1)) := by
  have h := ht.mul hf
  have hk : 0 < (2:ℕ)^k := by positivity
  rw [← pow_add,show 2^k+(2^k-1) = 2*2^k-1 by omega] at h
  rw [g.step,pow_succ']
  apply h.remove
  rw [norm_mul,norm_pow,norm_pow,(det_close hu).eq,fourteen]
  exact (mul_le_of_le_one_right (by positivity) h₀).trans_lt hs

theorem before_edge (g : Rec z f) (h₀ : ‖f 0‖ ≤ 1) (h₁ : Close (f 1) 1)
    (hl : 1/2 ≤ ‖z‖) (hu : ‖z‖ < 1)
    (k : ℕ) (hs : (1/2:ℝ)^(2^k) < ‖z‖^(2*(2^k-1))) :
    Close (tr z k) (z^(2^k)) ∧ Close (f (2^k)) (z^(2^k-1)) := by
  have hp : 0 < ‖z‖ := by linarith only [hl]
  induction k with
  | zero =>
    constructor
    · simp [tr,Close,hp]
    simpa using h₁
  | succ k ih =>
    rw [pow_succ'] at hs
    have hk : 0 < (2:ℕ)^k := by positivity
    obtain ⟨h,h'⟩ := descend hk hs (norm_nonneg _) hu.le
    obtain ⟨ht,hf⟩ := ih h
    refine ⟨?_,lift_step g h₀ hu ht hf h'⟩
    rw [tr,pow_succ (2:ℕ) k,pow_mul]
    apply (ht.pow 2).remove
    rw [norm_mul,two,norm_pow,norm_pow,norm_pow,(det_close hu).eq,fourteen]
    exact mul_radius hp hl hk h'

theorem Radius.product (h : Radius z (2^k)) (g : Rec z f) (h₀ : ‖f 0‖ ≤ 1)
    (h₁ : Close (f 1) 1) :
    Close (tr z k * f (2^k)) (z^(2*2^k-1)) := by
  obtain ⟨ht,hf⟩ := before_edge g h₀ h₁ h.lower h.lt k h.slack
  have hg := ht.mul hf
  have hk := h.size
  rwa [← pow_add,show 2^k+(2^k-1) = 2*2^k-1 by omega] at hg

end Sumsets.Spectra.IntegerFamily.Binary
