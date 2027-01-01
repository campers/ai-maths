module

public import SpectrumQuadraticQuestion

/-! In terms of products of exact classes, specify the greatest higher partner at each row. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Degrees
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Polynomial


/-- Finite partners, with the lower endpoint r included. -/
@[expose] def partners (z r : ℝ) : Set ℝ := {u | r ≤ u ∧ z ∈ Exact r * Exact u}

@[expose] def PartnerRule : Prop :=
  ∀ z : ℝ, Irrational z → ∀ r : ℝ, 2 ≤ r →
    ((uniformOrder z r = 0 ↔ partners z r = Ici r) ∧
     (uniformOrder z r = 0 ↔ z ∈ Exact r * {x | Liouville x}) ∧
     (0 < uniformOrder z r → IsGreatest (partners z r) (r+r^2/uniformOrder z r)) ∧
     ∀ b : ℝ, IsGreatest (partners z r) b ↔ r < b ∧ uniformOrder z r = r^2/(b-r))

@[expose] def ends (W r s t u v w : ℝ) :=
  {z ∈ Exact (1+W) | IsGreatest (partners z r) u ∧ IsGreatest (partners z s) v ∧
    IsGreatest (partners z t) w}

@[expose] def FamilyLink : Prop :=
  (∀ w : ℝ, 13/4 < w →
    ends (5/2) 2 3 (13/4) 10 273 w = first.E ((13/4)^2/(w-13/4))) ∧
  (∀ N : ℝ, 6 < N →
    ends 6 4 5 6 68 2905 N = second.E (36/(N-6)))

@[expose] def PartnerDegrees : Prop :=
  Two (ends (5/2) 2 3 (13/4) 10 273 (13/4+(13/4)^2/(11/2000)))
    17238280 18759933 4439621 (34782/100000) (34783/100000) ∧
  Two (ends 6 4 5 6 68 2905 72801)
    1021563415488 605022838303 80474229199 (20170/100000) (20171/100000)

end Sumsets.Spectra.Degrees
