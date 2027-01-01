module

public import RationalDecision
public import SpectrumDecision

/-! Rational thresholds, comparison with the two-value formula, and certified intervals. -/

@[expose] public section
namespace Sumsets.Spectra.Decide

open Set MeasureTheory

/-- For any two ordered arguments, the test is exactly comparison with the result of the
specialized recursion. If that recursion returns no dimension, every trial fails. -/
def PairAgreement : Prop :=
  ∀ (W x y : ℚ) (a : ℚ → ℚ) (d : ℚ),
    1 ≤ x → x < y → y < W → 0 ≤ d →
      (answer W [x,y] a d ↔ ∃ q, Duo.solve W x y (a x) (a y) = some q ∧ d ≤ q)

/-- For two increasing arguments use the explicit rational formula. -/
def passes (W : ℚ) (I : List ℚ) (a : ℚ → ℚ) (d : ℚ) : Bool :=
  match I with
  | [x,y] =>
    if x < y then (Duo.solve W x y (a x) (a y)).any (fun r => decide (d ≤ r))
    else answer W I a d
  | _ => answer W I a d

def width (n : ℕ) : ℚ := (1/2:ℚ)^n

def bisect (W : ℚ) (I : List ℚ) (a : ℚ → ℚ) : ℕ → ℚ
  | 0 => 0
  | n+1 =>
    let q := bisect W I a n
    if passes W I a (q + width (n+1)) then q + width (n+1) else q

def bracket (W : ℚ) (I : List ℚ) (a : ℚ → ℚ) (n : ℕ) : Option (ℚ × ℚ) :=
  if passes W I a 0 then
    let q := bisect W I a n
    some (q,q+width n)
  else none

def enclosed (lo hi : ℚ) (E : Set ℝ) : Prop :=
  E.Nonempty ∧ ENNReal.ofReal lo ≤ dimH E ∧ dimH E ≤ ENNReal.ofReal hi

def Brackets : Prop :=
  ∀ (W : ℚ) (I : List ℚ) (a : ℚ → ℚ) (n : ℕ), 1 < W → (∀ i ∈ I, 1 ≤ i ∧ i < W) →
    (bracket W I a n = none ↔ slice W I a = ∅) ∧
    ∀ lo hi : ℚ, bracket W I a n = some (lo,hi) →
      0 ≤ lo ∧ hi - lo = (1/2:ℚ)^n ∧ enclosed lo hi (slice W I a) ∧
        ∀ l u : ℝ, l < u → enclosed lo hi (slice W I a ∩ Ioo l u)

def Calculation : Prop := Decision ∧ PairAgreement ∧ Brackets

end Sumsets.Spectra.Decide
