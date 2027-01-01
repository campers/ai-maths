module

public import SpectrumFive
public import Mathlib.Algebra.Field.ZMod

/-! Every positive degree polynomial of degree at most two over the field with five elements has a root in the quadratic ring. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Progression
open Polynomial

local instance five_prime : Fact (Nat.Prime 5) := ⟨by decide⟩

local notation "ι" => algebraMap F E

theorem linear (b c : F) (hb : b ≠ 0) :
    ∃ z : E, ι b*z+ι c=0 := by
  refine ⟨ι (-c/b),?_⟩
  rw [← map_mul,← map_add,mul_div_cancel₀ _ hb,neg_add_cancel,map_zero]

theorem quadratic (a b c : F) (ha : a ≠ 0) :
    ∃ z : E, ι a*z^2+ι b*z+ι c=0 := by
  obtain ⟨x,y,h⟩ := squares (b^2-4*a*c)
  simp only [map_sub,map_mul,map_pow,map_ofNat] at h
  have h₂ : (2:F) ≠ 0 := by decide
  have hu : IsUnit (2*ι a) := by
    rw [← map_ofNat ι 2,← map_mul]
    exact (isUnit_iff_ne_zero.mpr (mul_ne_zero h₂ ha)).map ι
  obtain ⟨v,hv⟩ := hu.exists_right_inv
  let z := v*((⟨x,y⟩ : E)-ι b)
  have he : 2*ι a*z = (⟨x,y⟩ : E)-ι b := by
    rw [show z = v*((⟨x,y⟩ : E)-ι b) from rfl,← mul_assoc,hv,one_mul]
  have h₄ : IsUnit (4*ι a) := by
    rw [← map_ofNat ι 4,← map_mul]
    exact (isUnit_iff_ne_zero.mpr (mul_ne_zero (by decide : (4:F) ≠ 0) ha)).map ι
  refine ⟨z,h₄.mul_right_inj.mp ?_⟩
  rw [mul_zero]
  linear_combination h+(2*ι a*z+(⟨x,y⟩ : E)+ι b)*he

theorem expansion (P : F[X]) (h : P.natDegree ≤ 2) :
    P = C (P.coeff 2)*X^2+C (P.coeff 1)*X+C (P.coeff 0) := by
  ext n
  simp only [coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C]
  by_cases hn : n ≤ 2
  · interval_cases n <;> norm_num
  rw [coeff_eq_zero_of_natDegree_lt (show P.natDegree < n by omega)]
  simp [show n ≠ 0 by omega,show n ≠ 1 by omega,show n ≠ 2 by omega]

theorem small_root (P : F[X]) (h : 0 < P.natDegree) (g : P.natDegree ≤ 2) :
    ∃ z : E, aeval z P = 0 := by
  have e := expansion P g
  by_cases ha : P.coeff 2 = 0
  · have hb : P.coeff 1 ≠ 0 := by
      intro hh
      rw [ha,hh,map_zero,zero_mul,zero_mul,zero_add,zero_add] at e
      exact h.ne' ((congrArg Polynomial.natDegree e).trans (natDegree_C _))
    obtain ⟨z,hz⟩ := linear _ (P.coeff 0) hb
    refine ⟨z,?_⟩
    rw [e,ha]
    simpa using hz
  obtain ⟨z,hz⟩ := quadratic _ (P.coeff 1) (P.coeff 0) ha
  refine ⟨z,?_⟩
  rw [e]
  simpa using hz

end Sumsets.Spectra.IntegerFamily.Progression
