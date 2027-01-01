module

public import SpectrumPowerLaw
public import SpectrumPolynomialDegree

/-! The terminal quadratic and the transport identity at every saturated step. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {d e θ φ c b N : ℝ} {n k : ℕ}


theorem var_id (h : d ∈ domain) : variableZ d * (1-d) = 7-15*d := by
  rw [variableZ,sub_mul,mul_assoc,div_mul_cancel₀ _ (sub_pos.mpr (du h)).ne']
  ring

theorem var_bounds (h : d ∈ domain) : 9/2 < variableZ d ∧ variableZ d < 7 := by
  refine ⟨?_,?_⟩ <;> apply lt_of_mul_lt_mul_right _ (sub_nonneg.mpr (du h).le) <;>
    rw [var_id h] <;> linarith only [dp h,du' h]

theorem Cross.quadratic (H : Cross c d θ n) :
    (15-variableZ d)*second.S d θ n^2 -
      4*(variableZ d-3+2*c)*second.S d θ n+16*c = 0 := by
  have he := charge H.rate θ H.index
  have hz := var_id H.rate
  apply mul_right_cancel₀ (sub_pos.mpr (du H.rate)).ne'
  linarith only [congrArg (fun x => x*second.S d θ n^2) hz,
    congrArg (fun x => x*second.S d θ n) hz,congrArg (fun x => x*second.S d θ n) he,
    congrArg (fun x => c*x) he,congrArg (d * ·) H.product]

variable (H : Drive second d c θ n)
include H

theorem step_identity (hf : 0 < k ∨ θ = 1) (p q : ℝ) :
    second.len (second.T d θ k) *
      (((variableZ d-15)*p+(variableZ d+1)*q)*second.S d θ (k+1)-2*(q-p)) =
    16*(q*second.S d θ k-2*p) := by
  have ht := H.saturated hf
  have he := H.balance k
  have hz : variableZ d*(second.S d θ k+second.T d θ k-1) =
      (7-15*d)*(1+second.T d θ k) := by
    rw [← var_id (show d ∈ domain from ⟨H.lo.le,H.hi.le⟩),mul_assoc]
    exact congrArg (variableZ d * ·) (by linarith only [ht])
  rw [len_eq] at he ⊢
  have hp : 4*(second.T d θ k-3)*((variableZ d-15)*second.S d θ (k+1)+2) = -32 := by
    linarith only [hz,he,ht,congrArg (variableZ d * ·) he]
  have hq : 4*(second.T d θ k-3)*((variableZ d+1)*second.S d θ (k+1)-2) =
      16*second.S d θ k := by
    linarith only [hz,he,ht,congrArg (variableZ d * ·) he]
  linarith only [congrArg (p * ·) hp,congrArg (q * ·) hq]

end Sumsets.Spectra.IntegerFamily
