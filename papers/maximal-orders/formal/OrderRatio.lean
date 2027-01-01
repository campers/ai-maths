module

public import Maxima
public import IntegralOptima
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section
namespace MaxOrder.Packing
open Finset Real Main

open Filter
open scoped Topology

theorem ratio_rate (hin : PsiBound) : ∀ᶠ n : ℕ in atTop,
    |log ((G n : ℝ) / g n) / log (log n) - 1| ≤ 3000/log (log (log n)) := by
  filter_upwards [eventually_gt_atTop (0:ℕ), integer_rate hin] with n hn h
  rwa [log_ratio hn]

theorem ratio_limit (hin : PsiBound) :
    Tendsto (fun n : ℕ => log ((G n : ℝ) / g n) / log (log n)) atTop (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hh : Tendsto (fun n : ℕ => log (log (log n))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (hh.const_div_atTop 3000)
  simpa only [Real.norm_eq_abs] using ratio_rate hin

theorem ratio_power (hin : PsiBound) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ n : ℕ in atTop, (G n : ℝ) / g n = (log n) ^ (1 + e n) ∧
      |e n| ≤ 3000 / log (log (log n)) := by
  refine ⟨fun n => log ((G n : ℝ) / g n) / log (log n) - 1,?_,?_⟩
  · simpa only [sub_self] using (ratio_limit hin).sub_const 1
  have hh : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0:ℕ),hh.eventually (eventually_gt_atTop 1),
    ratio_rate hin] with n hn hl he
  refine ⟨?_,he⟩
  have hp := (G_max hn).2.1
  have hp' := (g_max n).2.1
  change 1 < log n at hl
  rw [add_sub_cancel]
  exact (Real.rpow_logb (by linarith : 0 < log n) hl.ne' (by positivity :
    0 < (G n : ℝ)/g n)).symm

end MaxOrder.Packing
