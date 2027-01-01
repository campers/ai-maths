module

public import ProductQuestion

/-! Local size of the set of first factors. -/

public section
noncomputable section
open Set
open scoped Pointwise ENNReal MeasureTheory
namespace Sumsets

@[expose] def Factors (z : ℝ) (A B : Set ℝ) :=
  {x ∈ A | z / x ∈ B}

/-- Every countable cover has a member of infinite d-dimensional Hausdorff measure. -/
@[expose] def LargeAt (d : ℝ) (F : Set ℝ) :=
  ∀ U : ℕ → Set ℝ, F ⊆ ⋃ n, U n → ∃ n, μH[d] (U n) = ∞

/-- Deleting any countable union of closed null sets still leaves a set
that is not σ-finite in critical Hausdorff measure. -/
@[expose] def Survives (d : ℝ) (F : Set ℝ) :=
  ∀ K : ℕ → Set ℝ, (∀ n, IsClosed (K n) ∧ MeasureTheory.volume (K n) = 0) →
    LargeAt d (F \ ⋃ n, K n)

/-- Every countable cover has a member with positive-measure closure. -/
@[expose] def ThickCover (F : Set ℝ) :=
  ∀ U : ℕ → Set ℝ, F ⊆ ⋃ n, U n → ∃ n, 0 < MeasureTheory.volume (closure (U n))

@[expose] def LocalSize (d : ℝ) (F : Set ℝ) :=
  ∀ a b : ℝ, a < b → dimH (F ∩ Ioo a b) = ENNReal.ofReal d ∧
    ThickCover (F ∩ Ioo a b) ∧ (d < 1 → Survives d (F ∩ Ioo a b))

@[expose] def FactorSpectrum : Prop :=
  (∀ r s : ℝ, 2 ≤ r → r ≤ s → ∀ z ∈ Exact r * Exact s,
    LocalSize (2/s) (Factors z (Exact r) (Exact s)) ∧
    LocalSize (2/s) (Factors z (Exact s) (Exact r))) ∧
  (∀ A : Set ℝ, ExponentClass A → ∀ z ∈ A * {x | Liouville x},
    LocalSize 0 (Factors z A {x | Liouville x}) ∧
    LocalSize 0 (Factors z {x | Liouville x} A)) ∧
  ∀ z : ℝ, z ≠ 0 → MeasureTheory.volume ((Factors z (Exact 2) (Exact 2))ᶜ) = 0

end Sumsets
