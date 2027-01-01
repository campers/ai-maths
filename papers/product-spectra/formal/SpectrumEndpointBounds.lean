module

public import SpectrumMovingTime
public import SpectrumPowerError

/-! Exponential error bounds along each family of endpoints. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Intervals
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {a : ℝ}

variable (ha : a ∈ Icc 1 second.ell)
include ha

@[expose] def rate (a : ℝ) (n : ℕ) := dim (endpoint n a)
@[expose] def finalRatio (a : ℝ) (n : ℕ) := second.T (rate a n) 1 n

theorem chosen : ∀ᶠ n in atTop, edge n a (endpoint n a) := by
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact (edge_iff hn ha).mpr rfl

theorem gap_decay : Decays (fun n => gap (rate a n)) := by
  refine ⟨8,by norm_num,?_⟩
  filter_upwards [chosen ha] with n hn
  have h := hn.2.1
  rw [rate,abs_of_pos (parameters h).2.2,le_div_iff₀ (pow_pos rho_pos n)]
  exact gap_upper h

theorem rate_rapid : Rapid (rate a) second.D := by
  have h := (rapid_const second.D).sub (gap_decay ha).rapid
  rw [sub_zero] at h
  exact h.congr (Eventually.of_forall fun n => by simp [gap])

theorem inv_decay : Decays (fun n => invDiff (rate a n)) := by
  have hD : 0 < second.D := by rw [fixed_data.1];norm_num
  have h := (gap_decay ha).mul (((rate_rapid ha).tends.mul_const second.D).inv₀
    (mul_pos hD hD).ne')
  simpa only [invDiff,div_eq_mul_inv,Pi.inv_apply] using h

theorem terminal_decay : Decays (fun n => finalRatio a n-5) := by
  refine ⟨1,one_pos,?_⟩
  filter_upwards [chosen ha] with n hn
  have hc := large hn.1
  have h := hn.2.1
  have t := drive_cross h hc.1
  have hr : second.endRatio (rate a n) 1 n ≤ 18 :=
    (ratio_le t.rate t.first n).trans (by linarith only [t.near])
  have hl : rho^n ≤ second.g/cOf (endpoint n a) := by
    refine (pow_le_pow_left₀ rho_pos.le (by norm_num [ell_value,rho] : rho ≤ second.ell) n).trans ?_
    exact (time_lower t.rate t.first n).trans h.start
  have ht := (le_div_iff₀ hc.1.1).mp hl
  unfold finalRatio rate
  rw [abs_of_pos (sub_pos.mpr t.beyond),t.bill,le_div_iff₀ (pow_pos rho_pos n)]
  have hs := mul_le_mul ht hr (rp t.rate t.first n).le (by norm_num [second])
  unfold rate at hs
  linarith only [hs,show second.g = 1/232 by rfl]

theorem last_rapid : Rapid (finalRatio a) 5 := by
  have h := (terminal_decay ha).rapid.add (rapid_const 5)
  rw [zero_add] at h
  exact h.congr (Eventually.of_forall fun n => sub_add_cancel _ _)

end Sumsets.Spectra.IntegerFamily.Intervals
