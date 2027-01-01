module

public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public noncomputable section

/-!
# Reciprocal logarithms of primes

We take the precise conclusion of the ComplexLogarithms challenge as a hypothesis.
The proof of that hypothesis has a separate export. See README.md.
-/

namespace MaxOrder
open Finset MvPolynomial

theorem linearIndependent_reciprocal {ι F : Type*} [Field F] [CharZero F]
    {x : ι → F} (hx : AlgebraicIndependent ℚ x) :
    LinearIndependent ℚ (fun i ↦ (x i)⁻¹) := by
  classical
  rw [linearIndependent_iff']
  intro s c hc i hi
  let g : MvPolynomial ι ℚ := ∑ j ∈ s, C (c j) * ∏ l ∈ s.erase j, X l
  have hzero : g = 0 := by
    apply hx
    rw [map_zero, ← mul_zero (∏ j ∈ s, x j), ← hc, Finset.mul_sum]
    dsimp [g]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [map_mul, aeval_C, map_prod, ← s.mul_prod_erase x hj, Algebra.smul_def]
    simp only [aeval_X]
    field_simp [hx.ne_zero j]
  let v : ι → ℚ := fun j ↦ if j = i then 0 else 1
  have hz : aeval v g = 0 := by rw [hzero, map_zero]
  dsimp only [g] at hz
  rw [map_sum, sum_eq_single_of_mem i hi] at hz
  · have ho : ∏ j ∈ s.erase i, v j = 1 := by
      apply prod_eq_one
      exact fun j hj ↦ ite_eq_right (mem_erase.mp hj).1
    simpa [ho] using hz
  · intro j _ hj
    rw [map_mul, map_prod, prod_eq_zero (mem_erase.mpr ⟨Ne.symm hj, hi⟩), mul_zero]
    simp [v]

/-- Exact mathematical hypothesis from the OpenAI declaration
OAI.NumberTheory.Transcendence.MixedTate.algebraicIndependent_pi_primeLogs. -/
def PrimeLogInput : Prop :=
  AlgebraicIndependent (algebraicClosure ℚ ℂ) (fun i : Option Nat.Primes =>
    Option.elim i (Real.pi : ℂ) (fun p => ↑(Real.log (p.val : ℝ))))

theorem prime_frequencies (h : PrimeLogInput) :
    LinearIndependent ℚ (fun p : Nat.Primes ↦ (Real.log (p.val : ℝ))⁻¹) := by
  apply linearIndependent_reciprocal
  apply AlgebraicIndependent.of_comp (Complex.ofRealAm.restrictScalars ℚ)
  unfold PrimeLogInput at h
  exact AlgebraicIndependent.restrictScalars
    (algebraMap ℚ (algebraicClosure ℚ ℂ)).injective (h.comp some (Option.some_injective _))

end MaxOrder
