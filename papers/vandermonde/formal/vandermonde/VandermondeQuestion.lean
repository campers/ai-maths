module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.KrullDimension.Basic

@[expose] public section

/-!
# The reduced Schur ideal at (0,1,3,6,9)

Fröberg and Shapiro, Math. Scand. 119 (2016), Version 3 on pp. 76–77
and Conjecture 2. Each row in the list below deletes one exponent and
subtracts the smallest remaining exponent. Only row 0 needs subtraction.
-/

noncomputable section
namespace Froberg
open MvPolynomial

abbrev S := MvPolynomial (Fin 4) ℂ

def indices : Fin 5 → ℕ := ![0,1,3,6,9]

def exponents : Fin 5 → Fin 4 → ℕ :=
  ![![0,2,5,8], ![0,3,6,9], ![0,1,6,9], ![0,1,3,9], ![0,1,3,6]]

/-- A primitive increasing list and every normalized subsequence of length four. -/
def Input : Prop :=
  StrictMono indices ∧ (∀ d : ℕ, (∀ i, d ∣ indices i - indices 0) → d = 1) ∧
  ∀ j i, exponents j i = indices (j.succAbove i) - indices (j.succAbove 0)

def powerMatrix {R : Type} [CommRing R] (x : Fin 4 → R) (e : Fin 4 → ℕ) :
    Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j => x j ^ e i

def W : S := (Matrix.vandermonde (X : Fin 4 → S)).det

def boundary : S := W * ∏ i : Fin 4, X i

def ReducedAlternants (f : Fin 5 → S) : Prop :=
  ∀ i, W * f i = (powerMatrix X (exponents i)).det

def BC (f : Fin 5 → S) : Ideal S := Ideal.span (Set.range f)

/-- All five quotients exist with a nonzero common denominator.
The quotient has dimension at least two and the ideal fails radicality.
Even after multiplying by any power of the boundary a witness survives. -/
def Counterexample : Prop :=
  Input ∧ W ≠ 0 ∧ ∃ f : Fin 5 → S, ReducedAlternants f ∧
    (∀ g, ReducedAlternants g → g = f) ∧
    2 ≤ ringKrullDim (S ⧸ BC f) ∧ ¬ (BC f).IsRadical ∧
    ∃ g : S, g ∈ (BC f).radical ∧ ∀ m : ℕ, boundary ^ m * g ∉ BC f

end Froberg
end
