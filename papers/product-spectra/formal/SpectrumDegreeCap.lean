module

public import SpectrumSelectedRoot
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! The fractional linear substitution preserves the generated field and hence the degree. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {N m : ℕ} {a b r c : ℚ} {s : ℝ}

open Polynomial IntermediateField

theorem undo {d : ℝ} (h : d ∈ domain) : (7-variableZ d)/(15-variableZ d) = d := by
  apply (div_eq_iff (show 15-variableZ d ≠ 0 by linarith only [(var_bounds h).2])).2
  linarith only [var_id h]

theorem base_eq {d : ℝ} (h : d ∈ domain) : ℚ⟮variableZ d⟯ = ℚ⟮d⟯ := by
  apply le_antisymm <;> rw [adjoin_simple_le_iff]
  · have hx := mem_adjoin_simple_self ℚ d
    exact sub_mem (ofNat_mem _ 7) (mul_mem (ofNat_mem _ 8) (div_mem hx (sub_mem (one_mem _) hx)))
  have hx := mem_adjoin_simple_self ℚ (variableZ d)
  have hy := div_mem (sub_mem (ofNat_mem _ 7) hx) (sub_mem (ofNat_mem _ 15) hx)
  rwa [undo h] at hy

theorem Root.integral (H : Root N m a b r c s) :
    IsIntegral ℚ (variableZ (dim N)) ∧ IsIntegral ℚ (dim N) := by
  have hp : equation a b r c m ≠ 0 := ne_zero_of_natDegree_gt (n:=0) (by
    rw [degree_eq H.index H.cap H.branch]; have := H.index; omega)
  have hz : IsIntegral ℚ (variableZ (dim N)) := IsAlgebraic.isIntegral (K := ℚ)
    ⟨_,hp,H.poly⟩
  have hh : ∀ j : ℕ, IsIntegral ℚ (j : ℝ) := isIntegral_natCast
  refine ⟨hz,?_⟩
  have hx := ((hh 7).sub hz).div ((hh 15).sub hz)
  norm_num only [Nat.cast_ofNat] at hx
  rwa [undo H.rate] at hx

theorem Root.cap_degree (H : Root N m a b r c s) : 0 < exponent N ∧ exponent N ≤ 2*m := by
  obtain ⟨hz,hd⟩ := H.integral
  have hp := degree_eq H.index H.cap H.branch
  have hn : equation a b r c m ≠ 0 := ne_zero_of_natDegree_gt (n:=0) (by rw [hp]; have := H.index; omega)
  refine ⟨minpoly.natDegree_pos hd,?_⟩
  rw [exponent,← IntermediateField.adjoin.finrank hd,← base_eq H.rate,
    IntermediateField.adjoin.finrank hz,← hp]
  exact natDegree_le_of_dvd (minpoly.dvd ℚ _ H.poly) hn

theorem upper : Upper := by
  intro N h
  obtain ⟨m,a,b,r,c,s,H⟩ := build_root h
  have ht := H.elapsed
  rw [ell_value] at ht
  dsimp only
  rw [← H.input]
  exact ⟨m,a,b,r,H.index,H.branch,ht.1,ht.2,degree_eq H.index H.cap H.branch,
    H.poly,H.cap_degree⟩

end Sumsets.Spectra.IntegerFamily
