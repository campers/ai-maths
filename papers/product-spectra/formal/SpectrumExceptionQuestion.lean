module

public import SpectrumPartnersQuestion

/-! Rational dimension at the integer exception recorded after Theorem 2. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees


/-- The exceptional partner value is in the first interval. -/
@[expose] def Exception : Prop :=
  let E := ends 6 4 5 6 68 2905 152772
  E.Nonempty ∧ dimH E = ENNReal.ofReal (670397/3323309) ∧
    (minpoly ℚ (dimH E).toReal).natDegree = 1 ∧
    ∀ r s : ℝ, r < s → (E ∩ Ioo r s).Nonempty ∧
      dimH (E ∩ Ioo r s) = ENNReal.ofReal (670397/3323309)

end Sumsets.Spectra.IntegerFamily
