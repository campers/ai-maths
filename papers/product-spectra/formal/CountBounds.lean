module

public import Sumsets

/-! Finite covers with a real upper bound on the number of centres. -/

public section
noncomputable section
open Set
namespace Sumsets

@[expose] def Count {α : Type} (s : Set α) (N : ℝ) : Prop :=
  ∃ f : Finset α, s ⊆ ↑f ∧ (f.card : ℝ) ≤ N

namespace Count

variable {α β : Type} {s t : Set α} {M N : ℝ}

theorem restrict (h : Count s M) (ht : t ⊆ s) : Count t M := by
  obtain ⟨f,hf,hm⟩ := h
  exact ⟨f,ht.trans hf,hm⟩

theorem up (h : Count s M) (hl : M ≤ N) : Count s N := by
  obtain ⟨f,hf,hm⟩ := h
  exact ⟨f,hf,hm.trans hl⟩

theorem empty (h : 0 ≤ N) : Count (∅ : Set α) N := ⟨∅,empty_subset _,by simpa⟩

theorem size (h : Count s M) : ∃ f : Finset α, ↑f = s ∧ (f.card : ℝ) ≤ M := by
  obtain ⟨f,hf,hm⟩ := h
  have hs := f.finite_toSet.subset hf
  refine ⟨_,hs.coe_toFinset,le_trans ?_ hm⟩
  exact_mod_cast Finset.card_le_card (show hs.toFinset ⊆ f from
    fun x hx => hf (by simpa using hx))

theorem bundle (h : Count s M) {G : α → Set β} (hn : 0 ≤ N)
    (hg : ∀ x ∈ s, Count (G x) N) : Count (⋃ x ∈ s, G x) (M*N) := by
  classical
  obtain ⟨f,rfl,hm⟩ := h.size
  have ht : ∀ x, ∃ t : Finset β, (x ∈ f → G x ⊆ ↑t) ∧ (t.card : ℝ) ≤ N := by
    intro x
    by_cases hx : x ∈ f
    · obtain ⟨g,hg',hn'⟩ := hg x hx
      exact ⟨g,fun _ => hg',hn'⟩
    exact ⟨∅, fun h => (hx h).elim, by simpa⟩
  choose g h₁ h₂ using ht
  refine ⟨f.biUnion g,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,hy⟩ := mem_iUnion₂.mp hy
    exact Finset.mem_biUnion.mpr ⟨x,hx,h₁ x hx hy⟩
  · apply le_trans (Nat.cast_le.mpr Finset.card_biUnion_le)
    rw [Nat.cast_sum]
    apply le_trans (Finset.sum_le_sum (fun x _ => h₂ x))
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hm hn

theorem union (hs : Count s M) (ht : Count t N) : Count (s ∪ t) (M+N) := by
  classical
  obtain ⟨f,hf,h₁⟩ := hs
  obtain ⟨g,hg,h₂⟩ := ht
  refine ⟨f ∪ g,by simpa only [Finset.coe_union] using Set.union_subset_union hf hg,?_⟩
  apply le_trans (Nat.cast_le.mpr (Finset.card_union_le f g))
  rw [Nat.cast_add]
  exact add_le_add h₁ h₂

theorem centres (a : ℝ) {R L : ℝ} (hr : 0 < R) :
    Count (Cover.Centres a R L) (1+4*L^2/R) := by
  obtain ⟨f,hf,hn⟩ := Cover.packing a (L := L) hr
  exact ⟨f,hf.symm.subset,hn⟩

end Count
end Sumsets
