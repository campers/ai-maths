module

public import SpectrumFiveTest
public import SpectrumBinaryFactor

/-! The factor found at two leaves at most two degrees. A second test at five excludes both. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Progression
open Polynomial

local notation "ψ" => algebraMap ℤ ℚ
local notation "φ" => algebraMap ℤ F

theorem complementary {P : ℤ[X]} {f : ℚ[X]} (hd : 0 < P.natDegree)
    (h : ¬Irreducible (P.map ψ)) (hi : Irreducible f) (hf : f ∣ P.map ψ)
    (hl : P.natDegree ≤ f.natDegree+2) :
    ∃ A B : ℤ[X], P = A*B ∧ 0 < A.natDegree ∧ A.natDegree ≤ 2 := by
  obtain ⟨a,b,e,ha,hb⟩ := Pencil.factors _ hd h
  have ha' := ne_zero_of_natDegree_gt ha
  have hb' := ne_zero_of_natDegree_gt hb
  rw [e,natDegree_mul ha' hb'] at hl
  rw [e,Polynomial.map_mul] at hf
  rcases hi.prime.dvd_or_dvd hf with ua|ub
  · have hn : (a.map ψ) ≠ 0 := ne_zero_of_natDegree_gt (n:=0) (by rw [Pencil.degree_map]; exact ha)
    have le := natDegree_le_of_dvd ua hn
    rw [Pencil.degree_map] at le
    exact ⟨b,a,e.trans (mul_comm _ _),hb,by omega⟩
  have hn : (b.map ψ) ≠ 0 := ne_zero_of_natDegree_gt (n:=0) (by rw [Pencil.degree_map]; exact hb)
  have le := natDegree_le_of_dvd ub hn
  rw [Pencil.degree_map] at le
  exact ⟨a,b,e,ha,by omega⟩

theorem test_primes {c : ℚ} {t : ℤ} {k : ℕ} (ht : (t:ℚ)*c=36)
    (hc : c ∈ Ioc (0:ℚ) (1/1856)) (h₂ : Binary.Good c) (hk : 1 ≤ k)
    (no_small : ∀ A B : ℤ[X], integral t (2^k) = A*B →
      0 < A.natDegree → A.natDegree ≤ 2 → False) : Irreducible (Binary.P c (2^k)) := by
  have hm : 2 ≤ 2^k := (pow_one (2:ℕ)).symm.le.trans (Nat.pow_le_pow_right (by decide) hk)
  have hf : ∃ f : ℚ[X], Irreducible f ∧ f ∣ Binary.P c (2^k) ∧ 2*(2^k-1) ≤ f.natDegree := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    rw [pow_succ']
    exact h₂.large_factor j
  obtain ⟨f,hi,hf,hl⟩ := hf
  have hd := integral_degree ht hm hc
  have hb : f ∣ (integral t (2^k)).map ψ := by
    rw [over_Q ht]
    exact dvd_mul_of_dvd_right hf _
  have hp : Irreducible ((integral t (2^k)).map ψ) := by
    by_contra h
    obtain ⟨A,B,e,ha,hu⟩ := complementary (by omega) h hi hb (by omega)
    exact no_small A B e ha hu
  rw [over_Q ht,irreducible_mul_iff] at hp
  have hn : (t:ℚ) ≠ 0 := by intro e; rw [e,zero_mul] at ht; norm_num at ht
  exact (hp.resolve_left fun h => h.1.not_isUnit (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hn))).1

theorem irreducible {c : ℚ} {t : ℤ} {k : ℕ} (ht : (t:ℚ)*c=36)
    (hc : c ∈ Ioc (0:ℚ) (1/1856)) (h₂ : Binary.Good c) (h₅ : φ t = 3)
    (hk : admissible k) : Irreducible (Binary.P c (2^k)) := by
  have hm : 2 ≤ 2^k := (pow_one (2:ℕ)).symm.le.trans (Nat.pow_le_pow_right (by decide) hk.1)
  apply test_primes ht hc h₂ hk.1
  exact fun _ _ e ha hu => excludes e (preserves ht hm hc h₅) ha hu (no_value h₅ hk)

end Sumsets.Spectra.IntegerFamily.Progression
