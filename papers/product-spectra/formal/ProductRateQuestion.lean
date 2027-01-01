module

public import ProductQuestion

/-! The uniform exponent and its relation to all higher partners. -/

public section
noncomputable section
open Filter Set
open scoped Pointwise
namespace Sumsets

@[expose] def UniformOrders (z r : ℝ) :=
  {d : ℝ | d = 0 ∨ 0 < d ∧ ∀ᶠ X : ℝ in atTop,
    ∃ q : ℚ, (q.den : ℝ) < X ∧ |z-(q:ℝ)| ≤ 1/(X^d * (q.den : ℝ)^r)}

@[expose] def uniformOrder (z r : ℝ) := sSup (UniformOrders z r)

@[expose] def UniformCriterion : Prop :=
  ∀ z : ℝ, Irrational z → ∀ r : ℝ, 2 ≤ r →
    IsLUB (UniformOrders z r) (uniformOrder z r) ∧
    0 ≤ uniformOrder z r ∧ uniformOrder z r ≤ 1 ∧
    (∀ s : ℝ, r ≤ s → (z ∈ Exact r * Exact s ↔ (s-r)*uniformOrder z r ≤ r^2)) ∧
    (z ∈ Exact r * {x | Liouville x} ↔ uniformOrder z r = 0)

/-- The finite-order bound also controls the relative decrease of the uniform
exponent. The second inequality applies even if z is Liouville. -/
@[expose] def UniformBounds : Prop :=
  (∀ z r t : ℝ, Irrational z → 2 ≤ r → r ≤ t →
    uniformOrder z t ≤ uniformOrder z r ∧
    (1-uniformOrder z t)/(t-1) ≤ (1-uniformOrder z r)/(r-1)) ∧
  ∀ z w r : ℝ, 2 ≤ w → z ∈ Exact w → 2 ≤ r →
    (w ≤ r → uniformOrder z r = 0) ∧
    (r < w → uniformOrder z r ≤ (w-r)/(w-1)) ∧
    (∀ t : ℝ, r ≤ t → t < w →
      uniformOrder z t/(w-t) ≤ uniformOrder z r/(w-r))

end Sumsets
