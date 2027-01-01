module

public import SpectrumSharp
public import SpectrumMainQuestion

/-! All unconditional parts of Theorem 2 on the prescribed products. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees


theorem interpretation : Interpretation := by
  constructor
  · intro N h
    refine ⟨fibre_eq h,?_⟩
    obtain ⟨n,θ,H⟩ := selected h
    rw [fibre_eq h,H.size.2]
  intro N h
  obtain ⟨m,a,b,r,c,s,H⟩ := build_root h
  exact ⟨H.integral.2.isAlgebraic,(IntermediateField.adjoin.finrank H.integral.2).symm⟩

theorem unconditional : Unconditional :=
  ⟨interpretation,all_real,increasing,power_law,growth,sharp⟩

end Sumsets.Spectra.IntegerFamily
