module

public import SpectrumQuadraticQuestion

/-! Family I of §8. The first two values and all three arguments are fixed. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.AllDegrees
open Polynomial Sumsets.Spectra.Three Sumsets.Spectra.Three.Family


/-- Put X=d/(1-d) in (18) and scale the initial vector by 60. -/
@[expose] def AB : ℕ → ℚ[X] × ℚ[X]
  | 0 => (C 53, C 60)
  | n+1 =>
    let (p,q) := AB n
    (C 2*q-p, C 2*(C 2*q-p)-C 2*X*p)

@[expose] def A (n : ℕ) := (AB n).1
@[expose] def B (n : ℕ) := (AB n).2
@[expose] def Z (n : ℕ) := C 2*B n-A n
@[expose] def U (n : ℕ) := A n*((1+X)*Z n-C (13/4)*X*B n)
@[expose] def V (n : ℕ) := B n*Z n

@[expose] def Reduced : Prop :=
  ∀ n, IsCoprime (U n) (V n) ∧ V n ≠ 0 ∧
    max (U n).natDegree (V n).natDegree = n+1

/-- Existence, exact degree and the same dimension on every open interval. -/
@[expose] def Realises (k : ℕ) (c : ℚ) : Prop :=
  0 < c ∧ (first.E c).Nonempty ∧
    (minpoly ℚ (dimH (first.E c)).toReal).natDegree = k ∧
    ∀ r s : ℝ, r < s → (first.E c ∩ Ioo r s).Nonempty ∧
      dimH (first.E c ∩ Ioo r s) = dimH (first.E c)

/-- Theorem 1, last assertion. -/
@[expose] def EveryDegree : Prop :=
  ∀ k : ℕ, 0 < k → ∃ c : ℚ, Realises k c

/-- A real interval of parameters on which the rational examples of a given degree are dense. -/
@[expose] def DenseDegrees : Prop :=
  ∀ k : ℕ, 0 < k → ∃ l u : ℝ, 0 < l ∧ l < u ∧
    ∀ a b : ℝ, l ≤ a → a < b → b ≤ u → ∃ c : ℚ, (c:ℝ) ∈ Ioo a b ∧ Realises k c

end Sumsets.Spectra.AllDegrees
