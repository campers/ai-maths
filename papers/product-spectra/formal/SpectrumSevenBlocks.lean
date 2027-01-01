module

public import SpectrumSevenQuestion

/-! Every complete block of 32 consecutive integers contributes seven candidates. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.AllRoots

/-- Modular offsets reaching 10, 14, 18, 22, 26, 30 and 2, in that order. -/
@[expose] def pick (l : ℕ) (i : ℕ × ℕ) :=
  l + (42+4*i.1-l%32)%32 + 32*i.2

theorem pick_mem (l s i j : ℕ) (hi : i < 7) (hj : j < s/32) :
    pick l (i,j) ∈ Finset.Ico l (l+s) ∧ seven (pick l (i,j)) := by
  simp only [pick,seven,Finset.mem_Ico]
  omega

theorem pick_injective (l i j a b : ℕ) (hi : i < 7) (ha : a < 7)
    (he : pick l (i,j) = pick l (a,b)) : i = a ∧ j = b := by
  simp only [pick] at he
  omega

theorem count_seven (l s : ℕ) (E : Finset ℕ) :
    ∃ D : Finset ℕ, D ⊆ Finset.Ico l (l+s) ∧
      (∀ N ∈ D, seven N ∧ N ∉ E) ∧ 7*(s/32) ≤ D.card+E.card := by
  classical
  let U := (Finset.Ico l (l+s)).filter seven
  have hU : 7*(s/32) ≤ U.card := by
    have h : ((Finset.range 7) ×ˢ (Finset.range (s/32))).card ≤ U.card := by
      apply Finset.card_le_card_of_injOn (pick l)
      · rintro ⟨i,j⟩ h
        simp only [Finset.mem_coe,Finset.mem_product,Finset.mem_range] at h
        exact Finset.mem_filter.mpr (pick_mem l s i j h.1 h.2)
      rintro ⟨i,j⟩ hij ⟨a,b⟩ hab e
      simp only [Finset.mem_coe,Finset.mem_product,Finset.mem_range] at hij hab
      exact Prod.ext_iff.mpr (pick_injective _ _ _ _ _ hij.1 hab.1 e)
    simpa using h
  refine ⟨U \ E,Finset.sdiff_subset.trans (Finset.filter_subset _ _),?_,?_⟩
  · intro N h
    obtain ⟨hu,he⟩ := Finset.mem_sdiff.mp h
    exact ⟨(Finset.mem_filter.mp hu).2,he⟩
  have hs : U ⊆ U \ E ∪ E := by
    intro i hi
    by_cases he : i ∈ E
    · exact Finset.mem_union_right _ he
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi,he⟩)
  exact hU.trans ((Finset.card_le_card hs).trans (Finset.card_union_le _ _))

end Sumsets.Spectra.IntegerFamily.AllRoots
