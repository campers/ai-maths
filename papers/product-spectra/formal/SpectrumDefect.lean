module

public import SpectrumTailOrder

/-! Keep the fixed points at D. The defect in one step is an explicit multiple of D-d plus the unused budget. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {d θ c : ℝ} {n : ℕ}


@[expose] def v : ℝ := 4415/689
@[expose] def gap (d : ℝ) := second.D-d
@[expose] def slack (d θ : ℝ) (k : ℕ) :=
  2-second.S d θ k-d*(1+second.T d θ k)

/-- The loss in the exact fixed-point identity at D. -/
@[expose] def defect (t r : ℝ) := (t-3)*(r-second.u)-(v-3)*(t-second.u)

theorem fixed_data :
    second.D = 65455/308473 ∧
    second.ell = 4*(second.u-3) ∧ second.ell * rho = 4*(v-3) ∧
    second.D * (1+second.u) = 2-second.σ := by
  norm_num [v,rho,second,Family.D,ell,len]

variable (H : Drive second d c θ n)
include H

theorem slack_bounds (k : ℕ) : 0 ≤ slack d θ k ∧ slack d θ k ≤ 6*gap d := by
  unfold slack
  refine ⟨by linarith only [H.charge_le k],?_⟩
  cases k with
  | zero =>
    rw [S]
    unfold gap
    have he := fixed_data.2.2.2
    linarith only [he,mul_le_mul_of_nonneg_left (H.ts 0).le H.dp.le,
      mul_le_mul_of_nonneg_right (show second.u ≤ 5 by norm_num [second]) (sub_nonneg.mpr H.hi.le)]
  | succ k =>
    unfold gap
    linarith only [H.charge (Nat.succ_pos k),H.hi]

theorem perturb (k : ℕ) :
    4*d*second.D*defect (second.T d θ k) (second.T d θ (k+1)) =
      gap d*(7*(second.T d θ k-3)-4) + second.D*slack d θ k := by
  have ht := H.save k
  rw [len_eq] at ht
  change (second.S d θ (k+1)-1/4)*(4*(second.T d θ k-3)) = second.S d θ k+3-1 at ht
  have hr := H.charge (Nat.succ_pos k)
  unfold gap defect slack
  rw [fixed_data.1]
  change 4*d*(65455/308473)*((second.T d θ k-3)*(second.T d θ (k+1)-777/190)-
    (4415/689-3)*(second.T d θ k-777/190)) = _
  linarith only [ht,congrArg (fun z => z*(second.T d θ k-3)) hr]

end Sumsets.Spectra.IntegerFamily
