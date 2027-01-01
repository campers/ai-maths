module

public import ProductRateQuestion

/-! Prescribing one uniform exponent function, or prescribing its values at two points. -/

public section
noncomputable section
open Filter Set
open scoped Pointwise
namespace Sumsets

@[expose] def HasLine (z v θ : ℝ) : Prop :=
  ∀ r : ℝ, 2 ≤ r → uniformOrder z r = max 0 ((v-r)/θ)

@[expose] def RealiseLines : Prop :=
  (∀ w v θ : ℝ, 2 < w → 2 ≤ v → v ≤ w → 1 < θ → v-1 ≤ θ →
    ∃ z ∈ Exact w, HasLine z v θ) ∧
  (∀ v θ : ℝ, 2 ≤ v → 1 < θ → v-1 ≤ θ →
    ∃ z : ℝ, Liouville z ∧ HasLine z v θ) ∧
  ∀ a : ℝ, 0 ≤ a → a ≤ 1 → ∃ z : ℝ, Liouville z ∧
    ∀ r : ℝ, 2 ≤ r → uniformOrder z r = a

@[expose] def TwoRows : Prop :=
  (∀ w r t a b : ℝ, 2 ≤ r → r < t → t < w →
    ((∃ z ∈ Exact w, uniformOrder z r = a ∧ uniformOrder z t = b) ↔
      0 ≤ a ∧ a ≤ (w-r)/(w-1) ∧ 0 ≤ b ∧
      (1-b)/(t-1) ≤ (1-a)/(r-1) ∧ b/(w-t) ≤ a/(w-r))) ∧
  (∀ r t a b : ℝ, 2 ≤ r → r < t →
    ((∃ z : ℝ, Liouville z ∧ uniformOrder z r = a ∧ uniformOrder z t = b) ↔
      0 ≤ b ∧ b ≤ a ∧ a ≤ 1 ∧ (1-b)/(t-1) ≤ (1-a)/(r-1)))

/-- At order seven, after prescribing the first cutoff at seven, the second
ranges over a closed interval. -/
@[expose] def SevenCutoffs : Prop :=
  ∀ u : ℝ, 3 ≤ u →
  ((∃ z ∈ Exact 7, (∀ s : ℝ, 2 ≤ s → (z ∈ Exact 2 * Exact s ↔ s ≤ 7)) ∧
                    (∀ s : ℝ, 3 ≤ s → (z ∈ Exact 3 * Exact s ↔ s ≤ u))) ↔
    273/16 ≤ u ∧ u ≤ 18)

end Sumsets
