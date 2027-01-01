module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Regular.RegularSequence

@[expose] public section

/-!
# The four-variable question, with only Mathlib imports

Neeraj Kumar, arXiv:1309.1098v2, p. 30, Question 4.15.
The problem is independent of all proof modules.
-/

def KumarQuestion : Prop :=
  let S := MvPolynomial (Fin 4) ℂ
  let p : ℕ → S := fun n => ∑ i : Fin 4, MvPolynomial.X i ^ n
  ∀ a b c : ℕ, 1 ≤ a → a < b → b < c →
    let g := Nat.gcd (Nat.gcd a b) c
    RingTheory.Sequence.IsRegular (R := S) S [p a, p b, p c] ↔
      ¬ (Odd (a / g) ∧ Odd (b / g) ∧ Odd (c / g)) ∧
      ¬ ∃ d : ℕ, 1 ≤ d ∧ (a, b, c) = (d, 2 * d, 5 * d)
