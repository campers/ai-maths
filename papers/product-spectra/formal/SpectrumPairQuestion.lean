module

public import SpectrumFormula

/-! Strict loss in the joint example in §4. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra

@[expose] def JointExample : Prop :=
  size (two 4 2 3 (3/7) (1/6)) (23/99) ∧
    size (one 4 2 (3/7)) (13/55) ∧ size (one 4 3 (1/6)) (7/25) ∧
    (23/99:ℝ) < min (13/55) (7/25) ∧
    ∀ v w : ℝ, v < w → size (two 4 2 3 (3/7) (1/6) ∩ Ioo v w) (23/99)

end Sumsets.Spectra
