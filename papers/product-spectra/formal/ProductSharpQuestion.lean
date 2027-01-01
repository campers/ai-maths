module

public import ProductQuestion

/-! The compact exceptional set of §7 works for an entire tail of finite orders. -/

public section
open Set
open scoped ENNReal MeasureTheory Pointwise
namespace Sumsets

/-- Fix the smaller order and a dimension strictly below the uniform bound.
The same compact set of irrational targets is missed at every sufficiently
large finite partner order. -/
@[expose] def CompactTail : Prop :=
  ∀ r : ℝ, 2 ≤ r → ∀ d : ℝ, 0 < d → d < 2/r →
    ∃ S : ℝ, r < S ∧ ∃ F : Set ℝ, IsCompact F ∧ (∀ z ∈ F, Irrational z) ∧
      ENNReal.ofReal d < dimH F ∧ ∀ s : ℝ, S < s → F ⊆ (Exact r * Exact s)ᶜ

end Sumsets
