module

public import SpectrumElevenCycle
public import SpectrumFiveTest

/-! At the second odd prime only a quadratic factor has to be excluded. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Progression
open Polynomial Sumsets.Spectra.IntegerFamily.Distribution

local notation "φ" => algebraMap ℤ L

theorem preserves11 {c : ℚ} {t : ℤ} {m : ℕ} (ht : (t:ℚ)*c=36)
    (hm : 2 ≤ m) (hc : c ∈ Ioc (0:ℚ) (1/1856)) (h : φ t = 9) :
    ((integral t m).map φ).natDegree = (integral t m).natDegree := by
  apply natDegree_map_of_leadingCoeff_ne_zero
  rw [leadingCoeff,integral_degree ht hm hc,integral_top ht hm,map_mul,map_sub,map_mul,
    map_pow,h,map_ofNat,map_ofNat,map_ofNat]
  decide +kernel

theorem constants (a b : L) : (587:R a b)=4 ∧ (1276:R a b)=0 ∧
    (15:R a b)=4 ∧ (144:R a b)=1 ∧ (9:R a b)*4^2=1 := by
  let f := algebraMap L (R a b)
  exact ⟨by simpa only [map_ofNat] using congrArg f (by decide : (587:L)=4),
    by simpa only [map_ofNat,map_zero] using congrArg f (by decide : (1276:L)=0),
    by simpa only [map_ofNat] using congrArg f (by decide : (15:L)=4),
    by simpa only [map_ofNat,map_one] using congrArg f (by decide : (144:L)=1),
    by simpa only [map_ofNat,map_one,map_mul,map_pow] using
      congrArg f (by decide : (9:L)*4^2=1)⟩

theorem column11 {a b : L} (z : R a b) (k : ℕ) :
    grow 587 1276 z (2^k) =
      (4*((pair z k).2-(pair z k).1),4*((z-4)*(pair z k).1)) := by
  have l := twice z (fun n => (grow 587 1276 z n).1)
    (fun n => (recurrence _ _ _ n).1) k 0
  have r := twice z (fun n => (grow 587 1276 z n).2)
    (fun n => (recurrence _ _ _ n).2) k 0
  obtain ⟨ha,hb,h₁,_,_⟩ := constants a b
  simp only [zero_add,grow,ha,hb,h₁] at l r ⊢
  apply Prod.ext
  · rw [l]
    simp only
    ring
  rw [r]
  simp only
  ring

theorem scale11 (a b : L) (k : ℕ) :
    pol false (2^k) (zeta a b) 9 = 4^2*test a b k := by
  rw [pol,ite_eq_right (by decide),column11]
  obtain ⟨_,_,h₁,h₂,_⟩ := constants a b
  simp only [line,coeff₀,h₁,h₂,test]
  ring

theorem no_value11 {t : ℤ} {k : ℕ} (ht : φ t = 9) (h : 1 ≤ k) (hk : ¬admissible k)
    (a b : L) : aeval (zeta a b) ((integral t (2^k)).map φ) ≠ 0 := by
  rw [into_ring,ht]
  change (aeval (zeta a b)).toRingHom (pol false (2^k) (X : L[X]) (C 9)) ≠ 0
  rw [map_pol]
  simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,aeval_X,map_ofNat,scale11]
  intro e
  have he := congrArg (fun z : R a b => 9*z) e
  change 9*(4^2*test a b k)=9*0 at he
  rw [← mul_assoc,(constants a b).2.2.2.2,one_mul,mul_zero] at he
  exact eleven_avoid h hk a b he

end Sumsets.Spectra.IntegerFamily.Progression
