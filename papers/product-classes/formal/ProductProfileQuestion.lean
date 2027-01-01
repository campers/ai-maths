module

public import ProductTargetQuestion
public import ProductFibreQuestion

/-! All pairs at once. The target z and its order w are the same in every test. -/

public section
noncomputable section
open Set
open scoped Pointwise ENNReal MeasureTheory
namespace Sumsets

@[expose] def Profile (w θ : ℝ) :=
  {z ∈ Exact w | ∀ r : ℝ, 2 ≤ r →
    (∀ s : ℝ, r ≤ s → (z ∈ Exact r * Exact s ↔ Rate r s w ≤ θ)) ∧
    (z ∈ Exact r * {x | Liouville x} ↔ w ≤ r)}

@[expose] def LastPair (r w θ : ℝ) :=
  {z ∈ Exact w | ∀ s : ℝ, r ≤ s → (z ∈ Exact r * Exact s ↔ Rate r s w ≤ θ)}

@[expose] def ProfileSize (w θ : ℝ) (A : Set ℝ) :=
  dimH A = ENNReal.ofReal (D w θ) ∧ LargeAt (D w θ) A

/-- Imposing the whole profile costs no dimension compared with fixing a single
finite last admissible partner for one lower exponent below w. -/
@[expose] def CompleteProfiles : Prop :=
  ∀ w θ : ℝ, 2 < w → w-1 ≤ θ → ProfileSize w θ (Profile w θ) ∧
    ∀ r : ℝ, 2 ≤ r → r < w → ProfileSize w θ (LastPair r w θ)

end Sumsets
