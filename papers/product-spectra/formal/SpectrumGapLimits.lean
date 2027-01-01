module

public import SpectrumGapEnvelope

/-! On either interval the two mixed bounds tend to the same pair of constants. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Intervals
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {N M A B d e c b x y t a : ℝ} {i j n m : ℕ}

theorem start_scale : Tendsto (fun n => start n/second.ell^n) atTop (𝓝 (8352*L₀)) := by
  simpa only [one_mul,mul_one,start] using leading (a:=1) ⟨le_rfl,ell_gt.le⟩

theorem finish_scale :
    Tendsto (fun n => finish n/second.ell^n) atTop (𝓝 (8352*second.ell*L₀)) :=
  leading ⟨ell_gt.le,le_rfl⟩

theorem start_gap : Tendsto (fun n => rho^n*gap (dim (start n))) atTop (𝓝 kappa) :=
  gap_limit ⟨le_rfl,ell_gt.le⟩

theorem finish_gap : Tendsto (fun n => rho^n*gap (dim (finish n))) atTop (𝓝 kappa) :=
  gap_limit ⟨ell_gt.le,le_rfl⟩

theorem next_scale :
    Tendsto (fun n => start (n+1)/second.ell^n) atTop (𝓝 (8352*second.ell*L₀)) := by
  have h := (start_scale.comp (tendsto_add_atTop_nat 1)).mul_const second.ell
  rw [show 8352*L₀*second.ell=8352*second.ell*L₀ by ring] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply,pow_succ]
  have hp := ell_pos
  field_simp

theorem next_gap :
    Tendsto (fun n => rho^n*gap (dim (start (n+1)))) atTop (𝓝 (kappa/rho)) := by
  have h := (start_gap.comp (tendsto_add_atTop_nat 1)).div_const rho
  refine h.congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply,pow_succ]
  have hp := rho_pos
  field_simp

theorem eventually_start : ∀ᶠ n in atTop, 0 ≤ start n := by
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact le_trans (by norm_num) (first_edge hn).1

theorem eventually_finish : ∀ᶠ n in atTop, 0 ≤ finish n :=
  (eventually_ge_atTop 2).mono fun _ h => finish_nonneg h

theorem first_min :
    Tendsto (fun n => gap (dim (finish n))*(start n)^gamma) atTop (𝓝 lowLimit) :=
  mixed finish_gap start_scale eventually_start

theorem first_max :
    Tendsto (fun n => gap (dim (start n))*(finish n)^gamma) atTop (𝓝 (rho*lowLimit)) :=
  high_eq ▸ mixed start_gap finish_scale eventually_finish

theorem last_min :
    Tendsto (fun n => gap (dim (start (n+1)))*(finish n)^gamma) atTop (𝓝 lowLimit) := by
  have h := mixed next_gap finish_scale eventually_finish
  rw [div_mul_eq_mul_div,high_eq,mul_div_cancel_left₀ _ rho_pos.ne'] at h
  exact h

theorem last_max :
    Tendsto (fun n => gap (dim (finish n))*(start (n+1))^gamma) atTop (𝓝 (rho*lowLimit)) := by
  rw [← high_eq]
  exact mixed finish_gap next_scale ((tendsto_add_atTop_nat 1).eventually eventually_start)

theorem asymptotic {ε : ℝ} (he : 0 < ε) : ∀ᶠ x : ℝ in atTop,
    lowLimit-ε < normalizedGap x ∧ normalizedGap x < rho*lowLimit+ε := by
  have hs := lt_mem_nhds (show lowLimit-ε < lowLimit by linarith)
  have ht := gt_mem_nhds (show rho*lowLimit < rho*lowLimit+ε by linarith)
  apply eventual_place
  filter_upwards [eventually_ge_atTop 2,first_min.eventually hs,first_max.eventually ht,
    last_min.eventually hs,last_max.eventually ht] with n hn h₁ h₂ h₃ h₄ y hy
  rcases le_total y (finish n) with h|h
  · obtain ⟨hl,hu⟩ := squeeze_gap (first_edge hn).1 ⟨hy.1,h⟩
    exact ⟨lt_of_lt_of_le h₁ hl,lt_of_le_of_lt hu h₂⟩
  obtain ⟨hl,hu⟩ := squeeze_gap (last_edge hn).1 ⟨h,hy.2.le⟩
  exact ⟨lt_of_lt_of_le h₃ hl,lt_of_le_of_lt hu h₄⟩

end Sumsets.Spectra.IntegerFamily.Intervals
