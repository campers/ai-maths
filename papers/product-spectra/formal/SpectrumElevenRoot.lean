module

public import SpectrumEleven
public import Mathlib.Algebra.Field.ZMod

/-! Quadratic quotients detect every quadratic factor, including squares of linear factors. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Progression
open Polynomial

local instance eleven_prime : Fact (Nat.Prime 11) := ⟨by decide⟩

theorem at_generator (a b : L) :
    aeval (zeta a b) (X^2-C b*X-C a) = 0 := by
  simp only [map_sub,map_mul,aeval_C,aeval_X,zeta,sq,
    QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
  ring

theorem quad_root (P : L[X]) (hd : P.natDegree = 2) :
    ∃ a b : L, aeval (zeta a b) P = 0 := by
  let h := P.coeff 2
  have hh : h ≠ 0 := by
    unfold h
    rw [← hd]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (n:=0) (by omega))
  let a := -P.coeff 0/h
  let b := -P.coeff 1/h
  have ha : h*a = -P.coeff 0 := mul_div_cancel₀ _ hh
  have hb : h*b = -P.coeff 1 := mul_div_cancel₀ _ hh
  have he : P = C h*X^2+C (P.coeff 1)*X+C (P.coeff 0) := by
    ext n
    simp only [coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C]
    by_cases hn : n ≤ 2
    · interval_cases n <;> norm_num [h]
    rw [coeff_eq_zero_of_natDegree_lt (show P.natDegree < n by omega)]
    simp [show n ≠ 0 by omega,show n ≠ 1 by omega,show n ≠ 2 by omega]
  have hq : P=C h*(X^2-C b*X-C a) := by
    rw [mul_sub,mul_sub,← mul_assoc (C h) (C b),← map_mul,← map_mul,ha,hb,map_neg,map_neg]
    simp only [neg_mul,sub_neg_eq_add]
    exact he
  exact ⟨a,b,by rw [hq,map_mul,at_generator,mul_zero]⟩

theorem no_quadratic {P A B : ℤ[X]} (he : P = A*B)
    (hp : (P.map (algebraMap ℤ L)).natDegree = P.natDegree)
    (h : ∀ a b : L, aeval (zeta a b) (P.map (algebraMap ℤ L)) ≠ 0) :
    A.natDegree ≠ 2 := by
  intro ha
  have hn : P ≠ 0 := by intro e; exact h 0 0 (by rw [e,Polynomial.map_zero,map_zero])
  subst P
  rw [Polynomial.map_mul,natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at hp
  have hle := natDegree_mul_le (p:=A.map (algebraMap ℤ L)) (q:=B.map (algebraMap ℤ L))
  have hb : (B.map (algebraMap ℤ L)).natDegree ≤ B.natDegree := natDegree_map_le
  have hc : (A.map (algebraMap ℤ L)).natDegree ≤ A.natDegree := natDegree_map_le
  obtain ⟨a,b,hz⟩ := quad_root (A.map (algebraMap ℤ L)) (by omega)
  exact h a b (by rw [Polynomial.map_mul,map_mul,hz,zero_mul])

end Sumsets.Spectra.IntegerFamily.Progression
