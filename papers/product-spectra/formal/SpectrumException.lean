module

public import SpectrumExceptionQuestion
public import SpectrumPartners

/-! Verify the rational exception by substituting the fraction into the one-step crossing. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees


theorem exception_window :
    Three.Window second (670397/3323309) (36/(152772-6)) 1 := by
  apply limits_one
  · constructor
    · exact Or.inr rfl
    all_goals norm_num [A,U,V,Family.low,Family.D,ell,len,second]
  norm_num [A,U,V,second]

theorem exception : Exception := by
  have h := exception_window
  unfold Exception
  rw [family_link.2 152772 (by norm_num)]
  refine ⟨h.size.1,h.size.2,?_,fun _ _ hs => h.local_size hs⟩
  rw [h.size.2,ENNReal.toReal_ofReal h.dp.le]
  exact minpoly.natDegree_eq_one_iff.mpr ⟨670397/3323309,by norm_num⟩

end Sumsets.Spectra.IntegerFamily
