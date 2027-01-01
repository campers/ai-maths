module

public import SpectrumPlaneDiscriminant
public import SpectrumPlaneFactor

/-! Irreducibility first in the parameter, with polynomial coefficients in z. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Distribution
open Polynomial

theorem top_nonzero {a b : ℚ} (ha : a+b ≠ 0) {m : ℕ} (hm : 2 ≤ m) :
    coeff₀ X (G a b m) (J a b m) ≠ 0 ∧ J a b m ≠ 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  refine ⟨?_,(column_top a b k).1.nonzero ha⟩
  have h : coeff₀ X (G a b (k+1)) (J a b (k+1)) = equation a b 0 0 (k+1) := by
    simp only [coeff₀,equation,map_zero,map_ofNat,map_neg,map_add,map_mul]
    ring
  rw [h]
  apply (eq_top _ _ _ _ _).nonzero
  rw [ite_eq_right (show k ≠ 0 by omega)]
  simpa using ha

theorem param_irred {m : ℕ} (hm : 2 ≤ m) (i : Bool) :
    Irreducible (pol i m (C X : ℚ[X][X]) X) := by
  have hp := primitive_param i (m:=m) (by omega)
  cases i
  · have hg : grow 587 1276 (X : ℚ[X]) m = column 587 1276 m := by
      simpa only [map_ofNat] using grow_Q 587 1276 m
    rw [as_line,hg] at hp ⊢
    exact param_linear (top_nonzero (a:=587) (b:=1276) (by norm_num) hm).1 hp
  have hg : grow 1 8 (X : ℚ[X]) m = column 1 8 m := by
    simpa only [map_ofNat,map_one] using grow_Q 1 8 m
  rw [as_conic,hg] at hp ⊢
  obtain ⟨h₀,hj⟩ := top_nonzero (a:=1) (b:=8) (by norm_num) hm
  apply param_quadratic (mul_ne_zero (by norm_num) h₀) hp
  intro y
  change y^2 ≠ (36*11*coeff₁ X (G 1 8 m) (J 1 8 m) (offset m))^2 -
      4*(11^2*coeff₀ X (G 1 8 m) (J 1 8 m))*(36^2*coeff₂ X (J 1 8 m) (offset m))
  rw [discriminant]
  exact cancel_square (mul_ne_zero (by norm_num) hj) (reduced_nonsquare hm) y

end Sumsets.Spectra.IntegerFamily.Distribution
