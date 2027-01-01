module

public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! The two specialisation statements used in §8. Neither assumes a result on Hilbert sets. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Pencil
open Polynomial


/-- Irreducibility of pU+V for all sufficiently large positive primes p.
The lower degree term leaves the leading coefficient divisible by p. -/
@[expose] def LargePrimes : Prop :=
  ∀ U V : ℤ[X], V.natDegree < U.natDegree →
    IsCoprime (U.map (algebraMap ℤ ℚ)) (V.map (algebraMap ℤ ℚ)) →
    ∀ᶠ p : ℕ in atTop, p.Prime →
      Irreducible ((C (p:ℤ)*U+V).map (algebraMap ℤ ℚ))

/-- Rational specialisations of full degree are dense for a rational function in lowest terms. -/
@[expose] def Dense : Prop :=
  ∀ U V : ℚ[X], IsCoprime U V → V ≠ 0 → 0 < max U.natDegree V.natDegree →
    ∀ l u : ℝ, l < u → ∃ c : ℚ, (c:ℝ) ∈ Ioo l u ∧
      Irreducible (U-C c*V) ∧
      (U-C c*V).natDegree = max U.natDegree V.natDegree

end Sumsets.Spectra.Pencil
