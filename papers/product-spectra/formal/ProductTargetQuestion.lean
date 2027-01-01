module

public import ProductQuestion

/-! The exponent of the target w is prescribed independently of the two factor orders. -/

public section
noncomputable section
open Set
open scoped Pointwise ENNReal MeasureTheory
namespace Sumsets

@[expose] def Rate (r s w : ℝ) := (s-r)/r^2*(w-r)

/-- Empty at and below the boundary, positive-dimensional with zero critical
measure above it. -/
@[expose] def LevelSize (A : Set ℝ) (w d : ℝ) : Prop :=
  0 < d ∧ dimH (Exact w \ A) = ENNReal.ofReal d ∧ μH[d] (Exact w \ A) = 0

@[expose] def ExactWindows : Prop :=
  ∀ w θ : ℝ, 2 < w → w-1 ≤ θ →
    ∃ C : ℝ, 1 ≤ C ∧ μH[D w θ] (Exact w ∩ {z | Scales z w θ C}) = ∞

@[expose] def TargetSpectrum : Prop :=
  ∀ r w : ℝ, 2 ≤ r → 2 ≤ w →
    (∀ s : ℝ, r ≤ s →
      (Exact w ⊆ Exact r * Exact s ↔ Rate r s w ≤ w-1) ∧
      (w-1 < Rate r s w → LevelSize (Exact r * Exact s) w (D w (Rate r s w)))) ∧
    (Exact w ⊆ Exact r * {x | Liouville x} ↔ w ≤ r) ∧
    (r < w → LevelSize (Exact r * {x | Liouville x}) w (2/w))

/-- One and the same Liouville number is omitted throughout the positive range.
There are also Liouville targets common to all pairs in every interval. -/
@[expose] def InfiniteTargets : Prop :=
  (∃ z : ℝ, Liouville z ∧ ∀ r : ℝ, 2 ≤ r →
    (∀ s : ℝ, r ≤ s → (z ∈ Exact r * Exact s ↔ s ≤ r*(r+1))) ∧
    z ∉ Exact r * {x | Liouville x}) ∧
  IsGδ UniversalProducts ∧ Dense (UniversalProducts ∩ {z | Liouville z})

end Sumsets
