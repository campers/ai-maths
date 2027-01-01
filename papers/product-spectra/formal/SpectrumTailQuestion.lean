module

public import SpectrumDriveQuestion
public import SpectrumPartnersQuestion

/-! The integer family of Theorem 2 on its full real parameter interval. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees


@[expose] def cOf (N : ℝ) := 36/(N-6)
@[expose] def qOf (N : ℝ) := (N-6)/8352
@[expose] def fibre (N : ℝ) := ends 6 4 5 6 68 2905 N
@[expose] def dim (N : ℝ) := (dimH (fibre N)).toReal

/-- Propagate n jumps after the middle visit. The first may fall short of its budget. -/
@[expose] def Selected (N d : ℝ) := ∃ (n : ℕ) (θ : ℝ), Drive second d (cOf N) θ n

/-- A single selection rule for both intervals of Proposition 8, including the boundaries. -/
@[expose] def AllReal : Prop :=
  ∀ N : ℝ, 66822 ≤ N →
    (fibre N).Nonempty ∧ dim N ∈ Ioo second.low second.D ∧
    (∀ d : ℝ, Selected N d ↔ d = dim N) ∧
    ∀ l r : ℝ, l < r → (fibre N ∩ Ioo l r).Nonempty ∧
      dimH (fibre N ∩ Ioo l r) = ENNReal.ofReal (dim N)

end Sumsets.Spectra.IntegerFamily
