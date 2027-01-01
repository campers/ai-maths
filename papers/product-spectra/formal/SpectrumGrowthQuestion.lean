module

public import SpectrumEliminateQuestion

/-! Algebraic degree on every integer in the family. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees


/-- Explicit two-sided form of the logarithmic degree estimate in Theorem 2. -/
@[expose] def Growth : Prop :=
  0 < gamma ∧ ∀ N : ℕ, 66822 ≤ N →
    gamma/22020 * Real.log N ≤ exponent N ∧
    (exponent N : ℝ) ≤ 2/Real.log (414/95) * Real.log N

end Sumsets.Spectra.IntegerFamily
