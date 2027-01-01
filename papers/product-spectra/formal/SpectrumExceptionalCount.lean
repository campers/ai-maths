module

public import SpectrumSumRanges

/-! A single uniform bound through every integer cutoff Y ≥ 2. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Distribution

@[expose] def logPrice := 1/Real.log (414/95)+1/Real.log 2

theorem logPrice_pos : 0 < logPrice := by
  have hl := log_ell
  have h₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
  unfold logPrice
  positivity

theorem lastIndex_le {Y : ℕ} (h : 2 ≤ Y) :
    ratio^(lastIndex Y) ≤ Real.sqrt Y ∧ (lastIndex Y:ℝ)+1 ≤ logPrice * Real.log Y := by
  have h₂ : (2:ℝ) ≤ Y := by exact_mod_cast h
  have hy : 0 < (Y:ℝ) := by linarith only [h₂]
  have hl := Real.log_le_log (by norm_num) h₂
  have h₁ := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hf : (lastIndex Y:ℝ) ≤ Real.log Y/Real.log (414/95) :=
    Nat.floor_le (div_nonneg (h₁.le.trans hl) log_ell.le)
  constructor
  · rw [Real.le_sqrt (pow_pos ratio_pos _).le hy.le,ratio_square,
      ← Real.log_le_log_iff (by positivity) hy,Real.log_pow]
    exact (le_div_iff₀ log_ell).mp hf
  rw [logPrice,add_mul,one_div_mul_eq_div,one_div_mul_eq_div]
  exact add_le_add hf ((le_div_iff₀ h₁).mpr (by simpa using hl))

theorem count (H : Hilbert) (Z : ∀ d, boundedGRH d) : Count := by
  obtain ⟨A,ha,h⟩ := sum_ranges (per_index H Z)
  have hp := logPrice_pos
  have hr := ratio_pos
  refine ⟨A*logPrice^4,by positivity,?_⟩
  intro Y hy
  obtain ⟨h₀,h₁⟩ := lastIndex_le hy
  refine ((Nat.cast_le.mpr (count_le Y)).trans (h _)).trans ?_
  calc
    _ ≤ A * Real.sqrt Y * (logPrice * Real.log Y)^4 := by gcongr
    _ = _ := by ring

end Sumsets.Spectra.IntegerFamily.Distribution
