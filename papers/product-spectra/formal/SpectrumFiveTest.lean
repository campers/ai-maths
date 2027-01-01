module

public import SpectrumFiveSplit
public import SpectrumFivePowers
public import SpectrumIntegralLine

/-! Reduction modulo five preserves the top coefficient and excludes any integer factor of degree one or two. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Progression
open Polynomial Sumsets.Spectra.IntegerFamily.Distribution

local notation "φ" => algebraMap ℤ F

theorem no_value {t : ℤ} {k : ℕ} (ht : φ t=3) (hk : admissible k) (z : E) :
    aeval z ((integral t (2^k)).map φ) ≠ 0 := by
  rw [into_ring,ht]
  change (aeval z).toRingHom (pol false (2^k) (X : F[X]) (C 3)) ≠ 0
  rw [map_pol]
  simpa [map_ofNat] using mod_test hk z

theorem preserves {c : ℚ} {t : ℤ} {m : ℕ} (ht : (t:ℚ)*c=36)
    (hm : 2 ≤ m) (hc : c ∈ Ioc (0:ℚ) (1/1856)) (h : φ t = 3) :
    ((integral t m).map φ).natDegree = (integral t m).natDegree := by
  apply natDegree_map_of_leadingCoeff_ne_zero
  rw [leadingCoeff,integral_degree ht hm hc,integral_top ht hm,map_mul,map_sub,map_mul,
    map_pow,h,map_ofNat,map_ofNat,map_ofNat]
  decide +kernel

theorem excludes {P A B : ℤ[X]} (he : P = A*B)
    (hp : (P.map φ).natDegree = P.natDegree) (hd : 0 < A.natDegree)
    (hl : A.natDegree ≤ 2) (h : ∀ z : E, aeval z (P.map φ) ≠ 0) : False := by
  have hn : P ≠ 0 := by
    intro e
    exact h 0 (by rw [e,Polynomial.map_zero,map_zero])
  subst P
  rw [Polynomial.map_mul,natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at hp
  have hle := natDegree_mul_le (p:=A.map φ) (q:=B.map φ)
  have hb : (B.map φ).natDegree ≤ B.natDegree := natDegree_map_le
  obtain ⟨z,hz⟩ := small_root (A.map φ) (by omega) (natDegree_map_le.trans hl)
  exact h z (by rw [Polynomial.map_mul,map_mul,hz,zero_mul])

end Sumsets.Spectra.IntegerFamily.Progression
