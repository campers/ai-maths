module

public import Mathlib.Algebra.GCDMonoid.FinsetLemmas
public import Mathlib.Data.Nat.Totient
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section

/-!
# Root quotients and a degree bound

Definitions and target statement. This file imports only Mathlib.
-/

open Finset Polynomial
noncomputable section
namespace TorsionCount

/-- The exact prime-power factors bigger than two are indexed by these primes. -/
def primes (n : ℕ) := n.primeFactors.filter fun p ↦ 2 < p^n.factorization p

def weight (n : ℕ) := ∑ p ∈ primes n, (p^n.factorization p).totient

def cost (n : ℕ) := max 2 (weight n)

variable {F : Type*} [Field F]

open scoped Classical in
def pairs (s : Finset F) := (s ×ˢ s).filter fun u ↦
  u.1 ≠ 0 ∧ u.2 ≠ 0 ∧ orderOf (u.1/u.2) ≠ 0

/-- Infinite order returns zero in Mathlib, so discard those ratios before taking the lcm. -/
def torsionOrder (s : Finset F) := (pairs s).lcm fun u ↦ orderOf (u.1/u.2)

open scoped Classical in
def nonzeroRoots (P : ℚ[X]) (F : Type*) [Field F] [CharZero F] :=
  (P.map (algebraMap ℚ F)).roots.toFinset.erase 0

/-- Any multiple of n as the joint torsion order forces at least
cost n distinct nonzero roots of a rational polynomial. -/
def RootCount : Prop := ∀ (n : ℕ), 1 < n → ∀ (P : ℚ[X]), P ≠ 0 →
  n ∣ torsionOrder (nonzeroRoots P (AlgebraicClosure ℚ)) →
    cost n ≤ (nonzeroRoots P (AlgebraicClosure ℚ)).card ∧ cost n ≤ P.natDegree

end TorsionCount
