module

public import SpectrumRoundedLimits

/-! The normalized error has a full interval of limits even on the integer sequence. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Intervals
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {N M A B d e c b x y t a : ℝ} {i j n m : ℕ}

theorem contained : limits ⊆ Icc lowLimit (rho*lowLimit) := by
  rintro y ⟨s,hs,hy⟩
  have h : Tendsto (fun n => (s n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hs.tendsto_atTop
  have ht (ε : ℝ) (he : 0 < ε) : lowLimit-ε ≤ y ∧ y ≤ rho*lowLimit+ε := by
    have hg := h.eventually (asymptotic he)
    exact ⟨ge_of_tendsto hy (hg.mono fun n hn => hn.1.le),
      le_of_tendsto hy (hg.mono fun n hn => hn.2.le)⟩
  constructor
  · by_contra! h₁
    linarith only [(ht ((lowLimit-y)/2) (by linarith only [h₁])).1,h₁]
  by_contra! h₂
  linarith only [(ht ((y-rho*lowLimit)/2) (by linarith only [h₂])).2,h₂]

theorem all_limits : Icc lowLimit (rho*lowLimit) ⊆ limits := by
  let f (a : ℝ) := kappa*(8352*a*L₀)^gamma
  have hc : ContinuousOn f (Icc 1 second.ell) := by
    apply continuousOn_const.mul
    apply ContinuousOn.rpow_const
    · fun_prop
    exact fun _ _ => Or.inr gamma_pos.le
  have h₁ : f 1 = lowLimit := by simp only [f,mul_one,lowLimit]
  have h₂ : f second.ell = rho*lowLimit := high_eq
  intro x hx
  rw [← h₂,← h₁] at hx
  obtain ⟨a,ha,rfl⟩ := intermediate_value_Icc ell_gt.le hc hx
  exact realized ha

theorem oscillation : Oscillation :=
  ⟨low_pos,separated,fun _ h => asymptotic h,Subset.antisymm contained all_limits⟩

end Sumsets.Spectra.IntegerFamily.Intervals
