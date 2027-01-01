module

public import SpectrumRationalQuestion

/-! A total rational algorithm for two exponents. The loop holds the current coefficient and sum. -/

public section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Duo

variable {W x y a b : ℚ}

@[expose] def valid (W x y a b : ℚ) : Prop :=
  1 ≤ x ∧ x < y ∧ y < W ∧ 0 ≤ a ∧ a ≤ (W-x)/W ∧ 0 ≤ b ∧
    (1-b)/y ≤ (1-a)/x ∧ b/(W-y) ≤ a/(W-x)

instance validDecidable (W x y a b : ℚ) : Decidable (valid W x y a b) := by
  unfold valid
  infer_instance

@[expose] def steps (y a b : ℚ) : ℕ := ⌈a/((y-1)*b)⌉₊

/-- Visit cost for a positive second value. The final geometric tail is included. -/
@[expose] def scan (W x y a b : ℚ) : ℕ → ℚ → ℚ → ℚ
  | 0, c, p => p+(ratCost x a W-a)*c
  | n+1, c, p =>
    if a*c ≤ b then p+(ratCost x a W-a)*c
    else
      let v := max (a*c/(W-x)) ((a*c-b)/(y-x))
      scan W x y a b n v (p+(x-1+a)*v)

/-- Return none outside the stated domain and for impossible prescriptions. -/
@[expose] def solve (W x y a b : ℚ) : Option ℚ :=
  if valid W x y a b then
    if a = 0 then some (2/(1+W))
    else
      let g := if b = 0 then ratCost x a y else scan W x y a b (steps y a b) 1 a
      some (min (ratValue x a W) (ratValue x a (x+a+a*(x-1+a)/(g-a))))
  else none

@[expose] def Decision : Prop :=
  ∀ W x y a b : ℚ,
    (solve W x y a b = none ↔ ¬ (1 ≤ x ∧ x < y ∧ y < W ∧ (two W x y a b).Nonempty)) ∧
    ∀ d : ℚ, solve W x y a b = some d →
      0 < d ∧ dimH (two W x y a b) = ENNReal.ofReal d

end Sumsets.Spectra.Duo
