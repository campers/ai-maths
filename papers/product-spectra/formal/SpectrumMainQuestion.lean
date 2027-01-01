module

public import SpectrumSharpQuestion
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! Statements about the actual dimensions and finite field degrees. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees


open IntermediateField

/-- Relate the real and integer functions to the geometric set and generated field. -/
@[expose] def Interpretation : Prop :=
  (∀ N : ℝ, 66822 ≤ N →
    fibre N = second.E (36/(N-6)) ∧ dimH (fibre N) = ENNReal.ofReal (dim N)) ∧
  ∀ N : ℕ, 66822 ≤ N → IsAlgebraic ℚ (dim N) ∧
    exponent N = Module.finrank ℚ ℚ⟮dim N⟯

/-- The assertions of Theorem 2 independent of the external distribution estimate. -/
@[expose] def Unconditional : Prop :=
  Interpretation ∧ AllReal ∧ Increasing ∧ PowerLaw ∧ Growth ∧ Sharp

end Sumsets.Spectra.IntegerFamily
