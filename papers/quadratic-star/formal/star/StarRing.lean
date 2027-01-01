module

public import StarInitial
public import StarIdeal

/-! The quotient and its eight standard elements. -/

@[expose] public section
noncomputable section
namespace StarExample
open MvPolynomial

abbrev A (k : Type*) [CommRing k] := Initial.Poly k ⧸ Initial.quadrics k

def xbar (k : Type*) [CommRing k] : Pt (A k) :=
  fun i => Ideal.Quotient.mk (Initial.quadrics k) (X i)

theorem xbar_on (k : Type*) [CommRing k] : On (xbar k) := by
  intro r
  have h : Initial.quadric r ∈ Initial.quadrics k := Ideal.subset_span ⟨r,rfl⟩
  have hz := Ideal.Quotient.eq_zero_iff_mem.mpr h
  cases r <;> simpa only [Initial.quadric, eqs, xbar, map_mul, map_sub] using hz

end StarExample
