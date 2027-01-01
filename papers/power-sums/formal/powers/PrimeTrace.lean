module

public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Trace.Basic

@[expose] public section

noncomputable section
namespace PowerSum

attribute [local instance] FractionRing.liftAlgebra

variable {B R : Type} [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
  [CommRing R] [IsDomain R] [Algebra B R] [FaithfulSMul B R] [Module.Finite B R]

/-- For a finite domain extension of an integrally closed domain, an element
integral over the larger ring has field trace in the smaller ring. -/
theorem integral_trace (w : FractionRing R) (hw : IsIntegral R w) :
    ∃ b : B, algebraMap B (FractionRing R) b =
      algebraMap (FractionRing B) (FractionRing R)
        (Algebra.trace (FractionRing B) (FractionRing R) w) := by
  have hi : IsIntegral B w := isIntegral_trans w hw
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
    (Algebra.isIntegral_trace (L := FractionRing B) hi)
  exact ⟨b, by rw [IsScalarTower.algebraMap_apply B (FractionRing B) (FractionRing R), hb]⟩

/-- In characteristic zero the same conclusion holds for the sum over all
embeddings fixing the fraction field of the smaller ring. -/
theorem integral_trace_sum [CharZero B] (w : FractionRing R) (hw : IsIntegral R w) :
    ∃ b : B, algebraMap B (AlgebraicClosure (FractionRing R)) b =
      ∑ σ : FractionRing R →ₐ[FractionRing B] AlgebraicClosure (FractionRing R), σ w := by
  obtain ⟨b, hb⟩ := integral_trace (B := B) w hw
  refine ⟨b, ?_⟩
  rw [← trace_eq_sum_embeddings,
    IsScalarTower.algebraMap_apply B (FractionRing R) (AlgebraicClosure (FractionRing R)),
    hb, ← IsScalarTower.algebraMap_apply]

end PowerSum
