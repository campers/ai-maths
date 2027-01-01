module

public import SpectrumPlaneQuestion

/-! Size of the integral input, before any change of coefficient field. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Distribution


/-- Uniform bounds for both integral forms in the coefficient convention of Theorem 1.2. -/
@[expose] def InputSize : Prop :=
  ∀ i : Bool, ∀ m : ℕ, 1 ≤ m →
    (family i m).totalDegree ≤ 2*m+2 ∧
      1 ≤ maxCoeff (family i m) ∧ maxCoeff (family i m) ≤ 2^(64*(m+1))

end Sumsets.Spectra.IntegerFamily.Distribution
