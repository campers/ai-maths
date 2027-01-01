module

public import SpectrumPlaneIrred
public import Mathlib.Algebra.Polynomial.Bivariate

/-! Exchange z and t, then pass from the polynomial ring to its fraction field. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Distribution
open Polynomial

theorem reverse_variables (m : ℕ) (i : Bool) :
    (asPoly (family i m)).map (mapRingHom (Int.castRingHom ℚ)) =
    Bivariate.swap (pol i m (C X : ℚ[X][X]) X) := by
  rw [coordinates_pol]
  change mapRingHom (mapRingHom (Int.castRingHom ℚ)) (pol i m (X : ℤ[X][X]) (C X)) =
    Bivariate.swap.toRingHom (pol i m (C X : ℚ[X][X]) X)
  rw [map_pol,map_pol]
  simp [Bivariate.swap_X,Bivariate.swap_Y]

theorem generic_irred : Generic := by
  intro i m hm
  have h := deg_pos (m:=m) (by omega) i
  refine ⟨h,?_⟩
  let f := mapRingHom (Int.castRingHom ℚ)
  have hi : Irreducible ((asPoly (family i m)).map f) := by
    rw [show f = mapRingHom (Int.castRingHom ℚ) by rfl,reverse_variables,MulEquiv.irreducible_iff]
    exact param_irred hm i
  have hf : Function.Injective f := Polynomial.map_injective _ Int.cast_injective
  have hn : ((asPoly (family i m)).map f).natDegree ≠ 0 := by
    rw [natDegree_map_eq_of_injective hf]
    exact Nat.ne_of_gt h
  rw [generic,← Polynomial.map_map]
  exact (hi.isPrimitive hn).irreducible_iff_irreducible_map_fraction_map.mp hi

end Sumsets.Spectra.IntegerFamily.Distribution
