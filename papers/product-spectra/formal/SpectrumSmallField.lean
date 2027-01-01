module

public import SpectrumTerminalField
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-! An extension of degree at most twice the degree of the dimension contains all spectral data. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {N m : ℕ} {a b r c : ℚ} {s x y z : ℝ}

open Polynomial IntermediateField

theorem eigen_degree (S : IntermediateField ℚ ℝ) (hz : z ∈ S)
    (hp : x+y = z) (hq : x*y = 14-2*z) :
    IsIntegral S x ∧ (minpoly S x).natDegree ≤ 2 := by
  let w : S := ⟨z,hz⟩
  let p : S[X] := C 1*X^2 + C (-w)*X + C (14-2*w)
  have hd : p.natDegree = 2 := natDegree_quadratic one_ne_zero
  have he : aeval x p = 0 := by
    simp only [p,map_mul,map_add,map_pow,aeval_X,aeval_C,map_one,map_neg,map_sub,map_ofNat]
    rw [S.algebraMap_apply]
    change 1*x^2 + -z*x + (14-2*z) = 0
    rw [← hq,← hp]
    ring
  have hn : p ≠ 0 := ne_zero_of_natDegree_gt (n:=0) (by rw [hd];decide)
  have ha : IsAlgebraic S x := ⟨p,hn,he⟩
  exact ⟨ha.isIntegral,(natDegree_le_of_dvd (minpoly.dvd S x he) hn).trans_eq hd⟩

theorem adjoin_eigen (S : IntermediateField ℚ ℝ) [FiniteDimensional ℚ S]
    (hz : z ∈ S) (hp : x+y = z) (hq : x*y = 14-2*z) :
    ∃ L : IntermediateField ℚ ℝ, S ≤ L ∧ x ∈ L ∧ FiniteDimensional ℚ L ∧
      Module.finrank ℚ L ≤ 2*Module.finrank ℚ S := by
  obtain ⟨hi,hd⟩ := eigen_degree S hz hp hq
  let := IntermediateField.adjoin.finiteDimensional hi
  let T := S⟮x⟯
  refine ⟨T.restrictScalars ℚ,?_,mem_adjoin_simple_self S x,?_,?_⟩
  · intro a ha
    exact T.algebraMap_mem (⟨a,ha⟩:S)
  · exact Module.Finite.trans (R:=ℚ) S T
  change Module.finrank ℚ T ≤ _
  rw [← Module.finrank_mul_finrank ℚ S T,mul_comm]
  exact Nat.mul_le_mul_right _ ((IntermediateField.adjoin.finrank hi).le.trans hd)

theorem Root.small_field (H : Root N m a b r c s)
    (h : Eigen a b s (variableZ (dim N)) x y) :
    ∃ L : IntermediateField ℚ ℝ, variableZ (dim N) ∈ L ∧ s ∈ L ∧ x ∈ L ∧ y ∈ L ∧
      FiniteDimensional ℚ L ∧ Module.finrank ℚ L ≤ 2*exponent N := by
  let z := variableZ (dim N)
  have hi := H.integral.1
  let := IntermediateField.adjoin.finiteDimensional hi
  have hz := mem_adjoin_simple_self ℚ z
  obtain ⟨L,hle,hx,hf,hd⟩ := adjoin_eigen ℚ⟮z⟯ hz h.1 h.2.1
  refine ⟨L,hle hz,hle H.terminal_field,hx,?_,hf,hd.trans_eq ?_⟩
  · have hy := sub_mem (hle hz) hx
    rwa [show z-x = y from by rw [show z = x+y from h.1.symm]; ring] at hy
  rw [exponent,← IntermediateField.adjoin.finrank H.integral.2,← base_eq H.rate]

end Sumsets.Spectra.IntegerFamily
