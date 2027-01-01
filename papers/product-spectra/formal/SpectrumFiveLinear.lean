module

public import SpectrumFiveTest

/-! At the remaining indices, evaluation just on the ground field still excludes a linear factor. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Progression
open Polynomial Sumsets.Spectra.IntegerFamily.Distribution

theorem linear_table : ∀ i : Fin 16, 1 ≤ i.val →
    ∀ a : F, value ⟨a,0⟩ i.val ≠ 0 := by decide +kernel

theorem scalar_avoid {k : ℕ} (hk : 1 ≤ k) (a : F) : value ⟨a,0⟩ k ≠ 0 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases h : k < 16
    · exact linear_table ⟨k,h⟩ hk a
    have he : pair (⟨a,0⟩ : E) k = pair ⟨a,0⟩ (k-12) := by
      simpa only [show k-16+16=k by omega,show k-16+4=k-12 by omega]
        using regular ⟨a,0⟩ (k-16)
    have hv : value ⟨a,0⟩ k = value ⟨a,0⟩ (k-12) := by unfold value; rw [he]
    rw [hv]
    exact ih _ (by omega) (by omega)

theorem scalar_value {t : ℤ} {k : ℕ} (ht : algebraMap ℤ F t = 3) (hk : 1 ≤ k) (a : F) :
    aeval (algebraMap F E a) ((integral t (2^k)).map (algebraMap ℤ F)) ≠ 0 := by
  rw [into_ring,ht]
  let z := (⟨a,0⟩ : E)
  change (aeval z).toRingHom (pol false (2^k) (X : F[X]) (C 3)) ≠ 0
  rw [map_pol]
  simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,aeval_X,map_ofNat]
  rw [pol,ite_eq_right (by decide),column_mod]
  have hv := scalar_avoid hk a
  change value z k ≠ 0 at hv
  simp only [value,line,coeff₀,show (144:E)=4 by decide] at hv ⊢
  convert hv using 2
  ring

local instance prime5 : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem linear_root (P : F[X]) (h : P.natDegree = 1) :
    ∃ a : F, aeval (algebraMap F E a) P = 0 := by
  obtain ⟨b,c,rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one h.le
  have hb : b ≠ 0 := by intro e; simp [e] at h
  refine ⟨-c/b,?_⟩
  rw [map_add,map_mul,aeval_C,aeval_C,aeval_X,← map_mul,← map_add,
    mul_div_cancel₀ _ hb,neg_add_cancel,map_zero]

theorem no_linear {P A B : ℤ[X]} (he : P = A*B)
    (hp : (P.map (algebraMap ℤ F)).natDegree = P.natDegree)
    (h : ∀ a : F, aeval (algebraMap F E a) (P.map (algebraMap ℤ F)) ≠ 0) :
    A.natDegree ≠ 1 := by
  intro ha
  have hn : P ≠ 0 := by intro e; exact h 0 (by rw [e,Polynomial.map_zero,map_zero])
  subst P
  rw [Polynomial.map_mul,natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at hp
  have hle := natDegree_mul_le (p:=A.map (algebraMap ℤ F)) (q:=B.map (algebraMap ℤ F))
  have hb : (B.map (algebraMap ℤ F)).natDegree ≤ B.natDegree := natDegree_map_le
  have hc : (A.map (algebraMap ℤ F)).natDegree ≤ A.natDegree := natDegree_map_le
  obtain ⟨a,hz⟩ := linear_root (A.map (algebraMap ℤ F)) (by omega)
  exact h a (by rw [Polynomial.map_mul,map_mul,hz,zero_mul])

end Sumsets.Spectra.IntegerFamily.Progression
