module

public import ProductRateQuestion

/-! Three values can be incompatible even when every pair is possible. -/

public section
noncomputable section
open Filter Set
namespace Sumsets

@[expose] def ChordRestriction : Prop :=
  ∀ z r s t : ℝ, Irrational z → 2 ≤ r → r < s → s < t →
    uniformOrder z s * (t-r) < uniformOrder z r * (t-s) + uniformOrder z t * (s-r) →
    uniformOrder z t * (r-1) ≤ 1 - uniformOrder z r ∧
    ∀ w : ℝ, t < w → z ∈ Exact w →
      uniformOrder z t * (w-1) * (r-1) ≤ (1 - uniformOrder z r)*(w-t)

@[expose] def PairOnly : Prop :=
  (∃ z ∈ Exact 7, uniformOrder z 2 = 3/4 ∧ uniformOrder z 3 = 1/2) ∧
  (∃ z ∈ Exact 7, uniformOrder z 2 = 3/4 ∧ uniformOrder z 4 = 3/8) ∧
  (∃ z ∈ Exact 7, uniformOrder z 3 = 1/2 ∧ uniformOrder z 4 = 3/8) ∧
  ¬∃ z ∈ Exact 7, uniformOrder z 2 = 3/4 ∧ uniformOrder z 3 = 1/2 ∧
    uniformOrder z 4 = 3/8

end Sumsets
