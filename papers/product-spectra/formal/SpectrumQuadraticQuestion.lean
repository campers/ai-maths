module

public import SpectrumPassQuestion
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.NumberTheory.Real.Irrational

/-! Two explicit degree-two dimensions in the families of Theorems 1 and 2. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Degrees
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Polynomial


/-- A real root in a specified interval that equals the Hausdorff dimension.
Irrationality and the degree of the minimal polynomial are separate conclusions. -/
@[expose] def Two (E : Set ℝ) (a b k l u : ℝ) : Prop :=
  E.Nonempty ∧ ∃ d ∈ Ioo l u, dimH E = ENNReal.ofReal d ∧
    a*d^2-b*d+k = 0 ∧ Irrational d ∧ (minpoly ℚ d).natDegree = 2 ∧
    ∀ r s : ℝ, r < s → (E ∩ Ioo r s).Nonempty ∧
      dimH (E ∩ Ioo r s) = ENNReal.ofReal d

/-- One rational prescription in each family of the manuscript. -/
@[expose] def Quadratics : Prop :=
  Two (first.E (11/2000)) 17238280 18759933 4439621 (34782/100000) (34783/100000) ∧
    Two (second.E (36/(72801-6))) 1021563415488 605022838303 80474229199
      (20170/100000) (20171/100000)

end Sumsets.Spectra.Degrees
