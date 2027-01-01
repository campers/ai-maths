module

public import SpectrumHeightsQuestion

/-! The seven classes and the full-degree criterion in §11. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.AllRoots
open Polynomial

/-- Seven of the thirty-two residue classes, equivalently 2 ≤ v₂(N-6) ≤ 4. -/
@[expose] def seven (N : ℕ) : Prop := N % 4 = 2 ∧ N % 32 ≠ 6

/-- Both eliminants have a factor within two of the full degree. -/
@[expose] def LargeFactors : Prop :=
  ∀ k N : ℕ, 1 ≤ k → 66822 ≤ N → seven N →
    let m := 2^k
    let c : ℚ := 36/((N:ℚ)-6)
    ∀ a b r : ℚ, branches a b r c m →
      ∃ f : ℚ[X], Irreducible f ∧ f ∣ equation a b r c m ∧ 2*m-2 ≤ f.natDegree

/-- One exceptional list of bounded cardinality for both branches at each dyadic index. -/
@[expose] def SevenClasses : Prop :=
  ∃ B : ℕ, ∀ k : ℕ, 1 ≤ k →
    let m := 2^k
    ∃ E : Finset ℕ, E.card ≤ B ∧
      ∀ N : ℕ, rangeOf N m → seven N → N ∉ E →
        let c : ℚ := 36/((N:ℚ)-6)
        ∀ a b r : ℚ, branches a b r c m →
          Irreducible (equation a b r c m) ∧
            (aeval (variableZ (dim N)) (equation a b r c m) = 0 → exponent N = 2*m)

/-- The interior of the first interval used in Proposition 10, including its right endpoint. -/
@[expose] def window (N m : ℕ) : Prop :=
  2*(414/95:ℝ)^m < qOf N ∧ qOf N ≤ 3*(414/95:ℝ)^m

/-- A bound for every integer subinterval, with the same constant at all dyadic indices. -/
@[expose] def SevenCount : Prop :=
  ∃ B : ℕ, ∀ k l s : ℕ, 1 ≤ k →
    (∀ N ∈ Finset.Ico l (l+s), window N (2^k)) →
    ∃ D : Finset ℕ, D ⊆ Finset.Ico l (l+s) ∧
      (∀ N ∈ D, seven N ∧ exponent N = 2*2^k) ∧ 7*(s/32) ≤ D.card+B

end Sumsets.Spectra.IntegerFamily.AllRoots
