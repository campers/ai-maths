module

public import SpectrumSpecialize
public import SpectrumBinaryCoefficients
public import SpectrumLargePrimes

/-! The coefficient at degree twice the index, computed over the integers. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Progression
open Polynomial Sumsets.Spectra.IntegerFamily.Distribution

/-- The full branch with the integer shift t. -/
@[expose] def integral (t : ℤ) (m : ℕ) : ℤ[X] := pol false m X (C t)

theorem into_ring {R : Type*} [CommRing R] (f : ℤ →+* R) (t : ℤ) (m : ℕ) :
    (integral t m).map f = pol false m X (C (f t)) := by
  change mapRingHom f (pol false m X (C t)) = _
  rw [map_pol]
  simp

theorem over_Q {c : ℚ} {t : ℤ} (ht : (t:ℚ)*c=36) (m : ℕ) :
    (integral t m).map (algebraMap ℤ ℚ) = C (t:ℚ)*Binary.P c m := by
  rw [into_ring,Binary.P,← full_spec m ht,spec]
  simp

theorem integral_top {c : ℚ} {t : ℤ} (ht : (t:ℚ)*c=36) {m : ℕ} (hm : 2 ≤ m) :
    (integral t m).coeff (2*m) = (144-2*t)*1863^2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  apply FaithfulSMul.algebraMap_injective ℤ ℚ
  rw [← coeff_map,over_Q ht,coeff_C_mul,Binary.P,(eq_top _ _ _ _ k).at_m,
    ite_eq_right (show k ≠ 0 by omega)]
  simp only [map_mul,map_pow,map_sub,map_ofNat,algebraMap_int_eq,eq_intCast]
  linear_combination (4*1863^2)*ht

theorem integral_degree {c : ℚ} {t : ℤ} (ht : (t:ℚ)*c=36) {m : ℕ}
    (hm : 2 ≤ m) (hc : c ∈ Ioc (0:ℚ) (1/1856)) : (integral t m).natDegree = 2*m := by
  have h : (t:ℚ) ≠ 0 := by intro e; rw [e,zero_mul] at ht; norm_num at ht
  rw [← Pencil.degree_map,over_Q ht,natDegree_C_mul h]
  exact degree_eq (by omega) hc (.inl ⟨rfl,rfl,rfl⟩)

end Sumsets.Spectra.IntegerFamily.Progression
