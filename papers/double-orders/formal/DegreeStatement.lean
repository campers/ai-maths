module

public import TorsionStatement
public import Mathlib.FieldTheory.Galois.Basic

@[expose] public section

/-!
# The field-degree constraint

A degree-k field supplies local divisors of the totients. Their product must
divide k. In the sum of the residual costs we omit ones, including any factor
of order two with trivial unit group.
-/

open Finset Polynomial
open scoped Classical
noncomputable section
namespace TorsionCount

def hasAllocation (n k d : ℕ) : Prop :=
  ∃ h : primes n → ℕ,
    (∀ i, 0 < h i ∧ h i ∣ (i.val ^ n.factorization i.val).totient) ∧
    (∏ i, (i.val ^ n.factorization i.val).totient / h i) ∣ k ∧
    (∑ i, if 2 ≤ h i then h i else 0) ≤ d

def fieldRoots {F : Type*} [Field F] [CharZero F] (K : IntermediateField ℚ F) (P : K[X]) :=
  (P.map (algebraMap K F)).roots.toFinset.erase 0

/-- Degree divisors for arbitrary polynomials over number fields in a Galois
extension. One can take F to be the algebraic closure of the rationals. -/
def DegreeLower : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [IsGalois ℚ F]
    (K : IntermediateField ℚ F) [FiniteDimensional ℚ K]
    (n : ℕ), 1 < n → ∀ (P : K[X]), P ≠ 0 →
    n ∣ torsionOrder (fieldRoots K P) →
    2 ≤ (fieldRoots K P).card ∧ (fieldRoots K P).card ≤ P.natDegree ∧
    hasAllocation n (Module.finrank ℚ K) (fieldRoots K P).card

end TorsionCount
