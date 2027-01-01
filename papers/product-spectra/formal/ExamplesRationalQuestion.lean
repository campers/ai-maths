module

public import SpectrumTailQuestion

/-! Rational bounds for the order-seven family. -/

public section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Intervals
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

/-- Pair consisting of the running cost and elapsed time. -/
@[expose] def traceAt (d θ : ℚ) : ℕ → ℚ × ℚ
  | 0 => (587/638,1)
  | i+1 =>
    let (s,q) := traceAt d θ i
    let t := (2-s)/d-1
    let w := if i = 0 then 777/190+θ*(t-777/190) else t
    let L := 4*(w-3)
    (1/4+(s+2)/L,q*L)

/-- Compare to zero only at positive indices. -/
@[expose] def testSign (N d θ : ℚ) (n : ℕ) : ℚ :=
  let s := (traceAt d θ n).1
  let t := (2-s)/d-1
  t-5-36/(N-6)*(1+(t-1)/s)

/-- Signed endpoint checks for a candidate enclosing interval. Both ends use
the same number of jumps. The first fractions may differ. -/
@[expose] def checkRate (n : ℕ) (N l u θ φ : ℚ) : Bool :=
  decide (66822 ≤ N ∧ 1 ≤ n ∧ (2 ≤ n ∨ θ = 1) ∧
    0 < θ ∧ θ ≤ φ ∧ φ ≤ 1 ∧
    (689/3828 ≤ l ∧ l ≤ 65455/308473) ∧ (689/3828 ≤ u ∧ u ≤ 65455/308473) ∧
    0 < testSign N l θ n ∧ testSign N u φ n < 0 ∧
    (traceAt l θ n).2 ≤ (N-6)/8352 ∧
    (N-6)/8352 ≤ (if φ = 1 then 414/95 else 1)*(traceAt u φ n).2)

/-- A rational guess for the fraction. Correctness only uses the checks it passes. -/
@[expose] def fractionAt (n : ℕ) (N d : ℚ) : ℚ :=
  let a := (traceAt d 0 n).2
  let b := (traceAt d 1 n).2
  min 1 (((N-6)/8352-a)/(b-a))

@[expose] def enclose (n : ℕ) (N l u : ℚ) : Bool :=
  checkRate n N l u (fractionAt n N l) (fractionAt n N u)

/-- A successful test gives a rigorous interval for the geometric dimension. -/
@[expose] def Sound : Prop :=
  ∀ (n : ℕ) (N l u : ℚ), enclose n N l u → (l:ℝ) < dim N ∧ dim N < (u:ℝ)

end Sumsets.Spectra.IntegerFamily.Intervals
