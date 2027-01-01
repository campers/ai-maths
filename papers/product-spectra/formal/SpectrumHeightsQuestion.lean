module

public import SpectrumMainQuestion
public import Mathlib.NumberTheory.Height.NumberField

/-! Height and uniform finiteness for all the roots of (25). -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.AllRoots
open Polynomial Height

/-- A slightly enlarged range containing both cases used in §10. -/
@[expose] def rangeOf (N m : ℕ) :=
  66822 ≤ N ∧ 1 ≤ m ∧ (N:ℝ) ≤ 500000*(414/95:ℝ)^m

/-- Height in a number field containing the root and the two eigenvalues of (23).
The logarithmic height used by Mathlib is scaled by the field degree. -/
@[expose] def UniformHeight : Prop :=
  ∃ C : ℝ, ∀ N m : ℕ, rangeOf N m →
    let c : ℚ := 36/((N:ℚ)-6)
    ∀ a b r : ℚ, branches a b r c m →
    ∀ (K : Type) [Field K] [NumberField K] (z x y : K), x+y = z → x*y = 14-2*z →
      aeval z (equation a b r c m) = 0 →
        logHeight₁ z ≤ C*Module.finrank ℚ K

/-- All the complex roots having degree at most two lie in one finite set. -/
@[expose] def SmallRoots : Prop :=
  {z : ℂ | (minpoly ℚ z).natDegree ≤ 2 ∧
    ∃ N m : ℕ, rangeOf N m ∧
      let c : ℚ := 36/((N:ℚ)-6)
      ∃ a b r : ℚ, branches a b r c m ∧ aeval z (equation a b r c m) = 0}.Finite

/-- For each index one bounded list suffices for both branches together. -/
@[expose] def SmallExceptions : Prop :=
  ∃ B : ℕ, ∀ m : ℕ, ∃ E : Finset ℕ, E.card ≤ B ∧
    ∀ N : ℕ, rangeOf N m → N ∉ E →
      let c : ℚ := 36/((N:ℚ)-6)
      ∀ a b r : ℚ, branches a b r c m → ∀ z : ℂ,
        aeval z (equation a b r c m) = 0 → 2 < (minpoly ℚ z).natDegree

end Sumsets.Spectra.IntegerFamily.AllRoots
