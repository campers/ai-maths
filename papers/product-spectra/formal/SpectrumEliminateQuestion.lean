module

public import SpectrumShapeQuestion

/-! The two polynomial branches of Theorem 2. Only the starting vector and the added constant change. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

open Polynomial

/-- Z in §10. -/
@[expose] def variableZ (d : ℝ) := 7-8*(d/(1-d))

/-- A common recurrence for (23) and (24). The second coordinate includes the factor two. -/
@[expose] def column (a b : ℚ) : ℕ → ℚ[X] × ℚ[X]
  | 0 => (C a,C b)
  | k+1 =>
    let (p,q) := column a b k
    (q-p,(X-C 15)*p+(X+1)*q)

@[expose] def G (a b : ℚ) (n : ℕ) := (column a b n).1
@[expose] def J (a b : ℚ) (n : ℕ) := (column a b n).2

@[expose] def shift (c : ℚ) (n : ℕ) := 4*16^n*(7452/11)*c

/-- The coefficient triple at a given index. -/
@[expose] def branches (a b r c : ℚ) (n : ℕ) :=
  (a = 587 ∧ b = 1276 ∧ r = 0) ∨ (a = 1 ∧ b = 8 ∧ r = shift c n)

@[expose] def equation (a b r c : ℚ) (n : ℕ) : ℚ[X] :=
  let E := G a b n + C r
  let F := J a b n
  (C 15-X)*E*E-C 2*(X+C (-3+2*c))*E*F+C (4*c)*F*F

@[expose] def exponent (N : ℕ) := (minpoly ℚ (dim N)).natDegree

/-- Degree of (25) and the upper bound in §10. -/
@[expose] def Upper : Prop :=
  ∀ N : ℕ, 66822 ≤ N →
    let c : ℚ := 36/((N:ℚ)-6)
    ∃ (n : ℕ) (a b r : ℚ), 1 ≤ n ∧ branches a b r c n ∧
      (414/95:ℝ)^n ≤ N ∧ (N:ℝ) ≤ 500000*(414/95:ℝ)^n ∧
      (equation a b r c n).natDegree = 2*n ∧
      aeval (variableZ (dim N)) (equation a b r c n) = 0 ∧
      0 < exponent N ∧ exponent N ≤ 2*n

end Sumsets.Spectra.IntegerFamily
