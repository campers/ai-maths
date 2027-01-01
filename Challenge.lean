module

public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! A counterexample to Schleischitz, Results Math. 78, 215 (2023),
Conjecture 2, p. 12. Compare equation (6), p. 6, and Definition 1, p. 7.
The complement is taken in the real line and addition is pointwise. -/

open Set
open scoped Pointwise ENNReal MeasureTheory

/-- A single compact set of Hausdorff dimension 1/7 misses the sumsets
for the exponent pairs (2,s) for every finite real s ≥ 7, including 7 and 30.
Here W r consists of the reals whose exact irrationality exponent is r.
The supremum is specified by IsLUB and the rationals use reduced denominators. -/
public theorem ExactSums.common_obstruction :
    let W := fun r : ℝ => {x : ℝ | IsLUB
      {u : ℝ | {q : ℚ | |x - (q : ℝ)| ≤ 1 / (q.den : ℝ) ^ u}.Infinite} r}
    ∃ F : Set ℝ, IsCompact F ∧ F ⊆ W 7 ∧ dimH F = (1 : ℝ≥0∞) / 7 ∧
      ∀ s : ℝ, 7 ≤ s → F ⊆ (W 2 + W s)ᶜ ∧
        (1 : ℝ≥0∞) / 7 ≤ dimH ((W 2 + W s)ᶜ) :=
  by sorry
