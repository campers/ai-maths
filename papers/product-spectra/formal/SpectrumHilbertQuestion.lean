module

public import SpectrumMainQuestion
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.NumberTheory.NumberField.DedekindZeta

/-! The input from Tang, Wu and Xu, Theorem 1.2. The uniform constant precedes both the polynomial and the range. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Distribution
open Polynomial

/-- Coordinate zero is the unknown. Coordinate one is the integer parameter. -/
abbrev Plane := MvPolynomial (Fin 2) ℤ

@[expose] def asPoly (p : Plane) : Polynomial ℤ[X] :=
  (MvPolynomial.finSuccEquiv ℤ 1 p).map (MvPolynomial.uniqueAlgEquiv ℤ (Fin 1)).toRingHom

@[expose] def deg (p : Plane) := (asPoly p).natDegree
@[expose] def maxCoeff (p : Plane) := p.support.sup fun i => (p.coeff i).natAbs

@[expose] def generic (p : Plane) : (RatFunc ℚ)[X] :=
  (asPoly p).map ((algebraMap ℚ[X] (RatFunc ℚ)).comp (mapRingHom (Int.castRingHom ℚ)))

@[expose] def specialize (p : Plane) (t : ℤ) : ℚ[X] :=
  (asPoly p).map (eval₂RingHom (Int.castRingHom ℚ) (t:ℚ))

@[expose] def good (p : Plane) (t : ℤ) : Prop :=
  (specialize p t).natDegree = deg p ∧ Irreducible (specialize p t)

@[expose] def failures (p : Plane) (T : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 T).filter fun n => ¬good p n

@[expose] def continuation (K : Type) [Field K] [NumberField K] (Z : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ Z {1}ᶜ ∧ ∀ s : ℂ, 1 < s.re → Z s = NumberField.dedekindZeta K s

@[expose] def boundedGRH (d : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K ≤ d →
    ∀ Z : ℂ → ℂ, continuation K Z → ∀ s : ℂ,
      0 < s.re → s.re < 1 → Z s = 0 → s.re = 1/2

@[expose] def scale (p : Plane) (T : ℕ) : ℝ :=
  Real.sqrt T * (p.totalDegree:ℝ)^2 *
    (2+(p.totalDegree:ℝ)+Real.log (2*(maxCoeff p:ℝ))+Real.log (2*(T:ℝ))) * Real.log (2*(T:ℝ))

/-- Theorem 1.2 is a hypothesis of the final implication. No external axiom is added. -/
@[expose] def Hilbert : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ p : Plane, 0 < deg p → Irreducible (generic p) →
    boundedGRH p.totalDegree → ∀ T : ℕ, 1 ≤ T → ((failures p T).card:ℝ) ≤ C*scale p T

end Sumsets.Spectra.IntegerFamily.Distribution
