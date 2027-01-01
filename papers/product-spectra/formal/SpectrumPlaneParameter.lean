module

public import SpectrumPlaneCommon
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.Polynomial.GaussLemma

/-! Primitivity over the polynomial ring in z follows by specialization at a root of any common divisor. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Distribution
open Polynomial

variable {R : Type*} [CommRing R]

theorem as_line (m : ℕ) (z : R) :
    pol false m (C z) X =
      C (coeff₀ z (grow 587 1276 z m).1 (grow 587 1276 z m).2)*X +
      C (144*(grow 587 1276 z m).2*((grow 587 1276 z m).2-(grow 587 1276 z m).1)) := by
  simp only [pol,line,coeff₀,map_mul,map_pow,map_sub,map_ofNat,Bool.false_eq_true,
    ite_false,(map_grow C _ _ _ _).1,(map_grow C _ _ _ _).2]

theorem as_conic (m : ℕ) (z : R) :
    pol true m (C z) X =
      C (11^2*coeff₀ z (grow 1 8 z m).1 (grow 1 8 z m).2)*X^2 +
      C (36*11*coeff₁ z (grow 1 8 z m).1 (grow 1 8 z m).2 (offset m))*X +
      C (36^2*coeff₂ z (grow 1 8 z m).2 (offset m)) := by
  simp only [pol,conic,coeff₀,coeff₁,coeff₂,offset,map_mul,map_pow,map_sub,map_add,map_ofNat,
    map_one,ite_true,(map_grow C _ _ _ _).1,(map_grow C _ _ _ _).2]

theorem nonzero_param (z : ℂ) (i : Bool) {m : ℕ} (hm : 1 ≤ m) :
    pol i m (C z) X ≠ 0 := by
  intro h
  have h₀ := congrArg (fun p : ℂ[X] => p.coeff 0) h
  have h₁ := congrArg (fun p : ℂ[X] => p.coeff 1) h
  cases i
  · simp only [as_line,coeff_add,coeff_C_mul_X,coeff_C,coeff_zero] at h₀ h₁
    norm_num only [add_zero,zero_add,ite_true,ite_false,zero_ne_one,one_ne_zero] at h₀ h₁
    exact (column_at (a:=587) (b:=1276) (by norm_num) (by norm_num) z hm).line h₁ h₀
  have h₂ := congrArg (fun p : ℂ[X] => p.coeff 2) h
  simp only [as_conic,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C,coeff_add,coeff_zero] at h₀ h₁ h₂
  norm_num only [ite_true,ite_false,OfNat.ofNat_ne_zero,show (0:ℕ) ≠ 2 by decide,one_ne_zero,
    zero_add,add_zero,show (1:ℕ) ≠ 2 by decide,show (2:ℕ) ≠ 1 by decide] at h₀ h₁ h₂
  apply (column_at (a:=1) (b:=8) (by norm_num) (by norm_num) z hm).conic
    (r:=offset m) (by unfold offset; norm_num)
  · exact (mul_eq_zero.mp h₂).resolve_left (by norm_num)
  · exact (mul_eq_zero.mp h₁).resolve_left (by norm_num)
  exact (mul_eq_zero.mp h₀).resolve_left (by norm_num)

theorem primitive_param (i : Bool) {m : ℕ} (hm : 1 ≤ m) :
    (pol i m (C X : ℚ[X][X]) X).IsPrimitive := by
  apply isPrimitive_iff_isUnit_of_C_dvd.mpr
  intro p hd
  rw [Polynomial.isUnit_iff_degree_eq_zero]
  by_contra hn
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ p hn
  have he := Polynomial.map_dvd (aeval z).toRingHom hd
  rw [Polynomial.map_C,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,hz,map_zero,zero_dvd_iff] at he
  change mapRingHom _ (pol i m _ _) = 0 at he
  rw [map_pol] at he
  exact nonzero_param z i hm (by simpa using he)

end Sumsets.Spectra.IntegerFamily.Distribution
