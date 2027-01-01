module

public import ProductFibreQuestion

/-! Centred packing on the real line. See G. A. Edgar, Packing measure as a gauge variation, §1A, (1.1)–(1.2). -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped Pointwise ENNReal Topology MeasureTheory
namespace Sumsets

namespace Packing

/-- An open ball of diameter h on the real line. -/
@[expose] def interval (x h : ℝ) : Set ℝ := Ioo (x-h/2) (x+h/2)

/-- A finite packing. Only centres, not necessarily whole intervals, belong to A. -/
@[expose] def valid (A : Set ℝ) (δ : ℝ) (F : Finset ℝ) (h : ℝ → ℝ) : Prop :=
  (↑F : Set ℝ) ⊆ A ∧ (∀ x ∈ F, 0 < h x ∧ h x ≤ δ) ∧
    (↑F : Set ℝ).PairwiseDisjoint fun x => interval x (h x)

/-- Finite sums suffice since an infinite sum of nonnegative terms is their supremum. -/
@[expose] def content (d δ : ℝ) (A : Set ℝ) : ℝ≥0∞ :=
  ⨆ (F : Finset ℝ) (h : ℝ → ℝ) (_ : valid A δ F h), ENNReal.ofReal (∑ x ∈ F, (h x)^d)

/-- Infimum over all positive diameter cutoffs. -/
@[expose] def pre (d : ℝ) (A : Set ℝ) : ℝ≥0∞ :=
  ⨅ δ : ℝ, ⨅ _ : 0 < δ, content d δ A

/-- Packing outer measure. The infimum runs over arbitrary countable covers. -/
@[expose] def mass (d : ℝ) (A : Set ℝ) : ℝ≥0∞ :=
  ⨅ (U : ℕ → Set ℝ) (_ : A ⊆ ⋃ n, U n), ∑' n, pre d (U n)

/-- Critical exponent defined by vanishing of the packing outer measure. -/
@[expose] def dimP (A : Set ℝ) : ℝ≥0∞ :=
  ⨅ d : ℝ, ⨅ _ : 0 ≤ d, ⨅ _ : mass d A = 0, ENNReal.ofReal d

end Packing

/-- Both orders can be infinite. Reversing the classes gives the other factor. -/
@[expose] def PackingSpectrum : Prop :=
  ∀ A B : Set ℝ, ExponentClass A → ExponentClass B →
    ∀ z ∈ A * B, ∀ a b : ℝ, a < b →
      Packing.dimP (Factors z A B ∩ Ioo a b) = 1

end Sumsets
