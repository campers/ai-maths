module

public import SpectrumAbsorb

/-! Return from the parameter to the difference from the rational limit. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {K : Type*} [Field K] [Height.AdmissibleAbsValues K]

open Height

theorem gap_height {z : K} (hz : logHeight₁ z ≤ 5417*wt K) :
    logHeight₁ (65455/308473-(7-z)/(15-z)) ≤ 11000*wt K := by
  grw [subH,divH,divH,subH,subH]
  have h₁ := bits K 65455 16 (by norm_num) (by norm_num)
  have h₂ := bits K 308473 19 (by norm_num) (by norm_num)
  have h₃ := bits K 7 3 (by norm_num) (by norm_num)
  have h₄ := bits K 15 4 (by norm_num) (by norm_num)
  norm_num at h₁ h₂ h₃ h₄
  linarith only [h₁,h₂,h₃,h₄,hz,wt_nonneg K]

end Sumsets.Spectra.IntegerFamily
