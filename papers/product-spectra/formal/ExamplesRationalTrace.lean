module

public import ExamplesResidualSign
public import ExamplesRationalQuestion

/-! Evaluate the crossing equation and elapsed time using rational arithmetic. -/

public section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Intervals
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable (d θ N : ℚ) (n : ℕ)

theorem trace_cast :
    ((traceAt d θ n).1 : ℝ) = second.S d θ n ∧
      ((traceAt d θ n).2 : ℝ) = second.Q d θ n := by
  induction n with
  | zero => norm_num [traceAt,S,Q,second]
  | succ j ih =>
    have hh : (if j = 0 then 777/190+(θ:ℝ)*(((2-second.S d θ j)/d-1)-777/190)
        else (2-second.S d θ j)/d-1) = second.T d θ j := by
      by_cases h : j = 0
      · rw [h,T_start,headRatio,t,S,Family.s]
        norm_num [second]
      rw [ite_eq_right h,T_pos_index (Nat.pos_of_ne_zero h)]
    rw [traceAt,cost_step,Q,len_eq]
    dsimp only
    push_cast [apply_ite]
    rw [ih.1,ih.2,hh]
    exact ⟨rfl,rfl⟩

theorem sign_cast (hn : 1 ≤ n) :
    (testSign N d θ n : ℝ) = residual (cOf N) d θ n := by
  rw [testSign,residual,endRatio,T_pos_index hn,cOf]
  dsimp only
  push_cast
  rw [(trace_cast d θ n).1]

theorem in_domain {u : ℚ} (h : 689/3828 ≤ u ∧ u ≤ 65455/308473) :
    (u:ℝ) ∈ domain := by
  have h₁ : second.low = ((689/3828:ℚ):ℝ) := by norm_num [second,low]
  have h₂ : second.D = ((65455/308473:ℚ):ℝ) := by norm_num [second,Family.D]
  rwa [domain,h₁,h₂,mem_Icc,Rat.cast_le,Rat.cast_le]

end Sumsets.Spectra.IntegerFamily.Intervals
