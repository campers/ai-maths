module

public import ExamplesRationalTrace

/-! Certify a switch at two consecutive integers. -/

public section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Intervals
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

/-- The same rational rate separates the two terminal costs and the two time budgets. -/
@[expose] def switchTest (n : ℕ) (a k d : ℚ) : Bool :=
  decide (66822 ≤ k ∧ 0 ≤ a ∧ (689/3828 ≤ d ∧ d ≤ 65455/308473) ∧
    testSign k d 1 n < 0 ∧ 0 < testSign (k+1) d 1 n ∧
    (k-6)/8352 < a*(traceAt d 1 n).2 ∧ a*(traceAt d 1 n).2 < (k+1-6)/8352)

@[expose] def switchBetween (n : ℕ) (a k : ℝ) : Prop :=
  errorAt n a k < 0 ∧ 0 < errorAt n a (k+1)

theorem switch_ok {n : ℕ} {a k d : ℚ} (hn : 1 ≤ n) (h : switchTest n a k d) :
    switchBetween n a k := by
  rw [switchTest,decide_eq_true_eq] at h
  obtain ⟨hN,ha,hd,h₁,h₂,h₃,h₄⟩ := h
  have H : 66822 ≤ (k:ℝ) := by exact_mod_cast hN
  have A : 0 ≤ (a:ℝ) := by exact_mod_cast ha
  have hl : residual (cOf k) d 1 n < 0 := by
    simpa only [sign_cast _ _ _ _ hn,Rat.cast_one,Rat.cast_zero] using
      (Rat.cast_lt (K:=ℝ)).mpr h₁
  have hu : 0 < residual (cOf (k+1)) d 1 n := by
    simpa only [sign_cast _ _ _ _ hn,Rat.cast_add,Rat.cast_one,Rat.cast_zero] using
      (Rat.cast_lt (K:=ℝ)).mpr h₂
  have hlo : qOf k < (a:ℝ)*second.Q d 1 n := by
    have h' := (Rat.cast_lt (K:=ℝ)).mpr h₃
    rw [(show qOf k = (((k-6)/8352:ℚ):ℝ) by simp [qOf])]
    simpa only [Rat.cast_mul,(trace_cast d 1 n).2,Rat.cast_one] using h'
  have hhi : (a:ℝ)*second.Q d 1 n < qOf (k+1) := by
    have h' := (Rat.cast_lt (K:=ℝ)).mpr h₄
    rw [(show qOf (k+1) = (((k+1-6)/8352:ℚ):ℝ) by simp [qOf])]
    simpa only [Rat.cast_mul,(trace_cast d 1 n).2,Rat.cast_one] using h'
  have hc := (large H).1
  have hb := (large (by linarith only [H] : 66822 ≤ (k:ℝ)+1)).1
  have G := in_domain hd
  have x := rate_before hc full_param hn (Or.inr rfl) G hl
  have y := rate_after hb full_param hn G hu
  exact ⟨sub_neg.mpr (hlo.trans_le (mul_le_mul_of_nonneg_left
      (time_order (standard hc hn).rate G full_param x.le n) A)),
    sub_pos.mpr ((mul_le_mul_of_nonneg_left
      (time_order G (standard hb hn).rate full_param y.le n) A).trans_lt hhi)⟩

end Sumsets.Spectra.IntegerFamily.Intervals
