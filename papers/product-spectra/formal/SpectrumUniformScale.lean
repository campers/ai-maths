module

public import SpectrumIndexRange

/-! One absolute bound for the analytic price at each index. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Distribution

theorem degree_scale (i : Bool) {m : ℕ} (h : 1 ≤ m) :
    ((family i m).totalDegree:ℝ) ≤ 2*(m+1:ℝ) := by
  rw [mul_add,mul_one]
  exact_mod_cast (input_size i m h).1

theorem height_scale (i : Bool) {m : ℕ} (h : 1 ≤ m) :
    2+((family i m).totalDegree:ℝ)+Real.log (2*(maxCoeff (family i m):ℝ))+
      Real.log (2*(cutoff m:ℝ)) ≤ 100*(m+1:ℝ) := by
  linarith only [degree_scale i h,log_coeff (i:=i) h,log_cutoff m,Nat.cast_nonneg (α:=ℝ) m]

theorem price_bound (i : Bool) {m : ℕ} (h : 1 ≤ m) :
    scale (family i m) (cutoff m) ≤ 8000000*ratio^m*(m+1:ℝ)^4 := by
  have hl : (1:ℝ) ≤ cutoff m := by exact_mod_cast cutoff_pos m
  have hu : (1:ℝ) ≤ maxCoeff (family i m) := by exact_mod_cast (input_size i m h).2.1
  have h₁ := Real.log_nonneg (by linarith only [hl] : (1:ℝ) ≤ 2*cutoff m)
  have h₂ := Real.log_nonneg (by linarith only [hu] : (1:ℝ) ≤ 2*maxCoeff (family i m))
  have hr := ratio_pos
  unfold scale
  calc
    _ ≤ 1000*ratio^m * (2*(m+1:ℝ))^2 * (100*(m+1:ℝ)) * (20*(m+1:ℝ)) := by
      gcongr
      · exact sqrt_cutoff m
      · exact degree_scale i h
      · exact height_scale i h
      exact log_cutoff m
    _ = _ := by ring

end Sumsets.Spectra.IntegerFamily.Distribution
