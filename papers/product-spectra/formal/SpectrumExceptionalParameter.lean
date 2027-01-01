module

public import SpectrumMateBound
public import SpectrumPlaneParameter
public import SpectrumSpecialize

/-! An individual complex root can occur for at most three inputs at any fixed index. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.AllRoots
open Polynomial Sumsets.Spectra.IntegerFamily.Distribution

theorem param_first (m : ℕ) (z : ℂ) : (pol false m (C z) X).natDegree ≤ 1 := by
  rw [as_line]
  exact (natDegree_add_le _ _).trans (max_le
    ((natDegree_C_mul_le _ _).trans (natDegree_X.le)) (by rw [natDegree_C]; decide))

theorem param_second (m : ℕ) (z : ℂ) : (pol true m (C z) X).natDegree ≤ 2 := by
  rw [as_conic]
  refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
    (max_le ?_ ?_)) (by rw [natDegree_C]; decide))
  · exact (natDegree_C_mul_le _ _).trans (by simp)
  exact (natDegree_C_mul_le _ _).trans (by simp)

@[expose] def candidates (m : ℕ) (z : ℂ) : Finset ℂ :=
  (pol false m (C z) X).roots.toFinset ∪ (pol true m (C z) X).roots.toFinset

theorem candidates_size (m : ℕ) (z : ℂ) : (candidates m z).card ≤ 3 := by
  have h₁ := (card_roots' _).trans (param_first m z)
  have h₂ := (card_roots' _).trans (param_second m z)
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add
    ((Multiset.toFinset_card_le _).trans h₁) ((Multiset.toFinset_card_le _).trans h₂))

theorem at_parameter (i : Bool) (m : ℕ) (t : ℤ) (z : ℂ) :
    eval (t:ℂ) (pol i m (C z) X) = aeval z (specialize (Distribution.family i m) t) := by
  rw [spec]
  change evalRingHom (t:ℂ) (pol i m _ _) = (aeval z).toRingHom (pol i m _ _)
  rw [map_pol,map_pol]
  simp

theorem candidate {m N : ℕ} {a b r c : ℚ} {z : ℂ} (h : rangeOf N m)
    (hc : c = 36/((N:ℚ)-6)) (hb : branches a b r c m)
    (he : aeval z (equation a b r c m) = 0) : (N:ℂ)-6 ∈ candidates m z := by
  let t : ℤ := (N:ℤ)-6
  have hn : (6:ℚ) < N := by have := h.1; exact_mod_cast (show 6 < N by omega)
  have ht : (t:ℚ)*c=36 := by simp [hc,t,mul_div_cancel₀ _ (sub_pos.mpr hn).ne']
  obtain ⟨i,u,_,hu⟩ := branch_spec ht hb
  have hv : (t:ℂ) ∈ (pol i m (C z) X).roots.toFinset := by
    rw [Multiset.mem_toFinset,mem_roots (nonzero_param z i h.2.1),IsRoot,
      at_parameter,hu,map_mul,he,mul_zero]
  have hw : (N:ℂ)-6 = t := by simp [t]
  rw [candidates,Finset.mem_union,hw]
  cases i
  · exact Or.inl hv
  exact Or.inr hv

end Sumsets.Spectra.IntegerFamily.AllRoots
