module

public import Counterexample
public import Optimise

/-!
Counterexamples to Conjecture 2 of Schleischitz, arXiv:2002.08228v5.
All problem definitions are in SumsetQuestion, which imports only Mathlib.
-/

public section
open Set
open scoped Pointwise ENNReal MeasureTheory
namespace Sumsets

theorem exact_subset {r s : ℝ} (hr : 2 ≤ r) (hs : r*(r+1) < s) :
    (Low r + High s)ᶜ ⊆ (Exact r + Exact s)ᶜ := by
  rw [← finite_agreement hr, ← finite_agreement (r := s) (by nlinarith)]
  apply compl_subset_compl.mpr
  intro z hz
  obtain ⟨y,hy,x,hx,he⟩ := Set.mem_add.mp hz
  exact Set.mem_add.mpr ⟨y,⟨r,le_rfl,hy⟩,x,Or.inl ⟨s,le_rfl,hx⟩,he⟩

theorem finite_bound {r s : ℝ} (hr : 2 ≤ r) (hs : r*(r+1) < s) :
    ENNReal.ofReal (Lower r s) ≤ dimH ((Exact r + Exact s)ᶜ) :=
  ((bounds r hr).1 s hs).trans (dimH_mono (exact_subset hr hs))

theorem positive_range {r s : ℝ} (hr : 2 ≤ r) (hs : r*(r+1) < s) :
    0 < dimH ((Exact r + Exact s)ᶜ) := by
  apply lt_of_lt_of_le _ ((first_bound hr hs).trans (dimH_mono (exact_subset hr hs)))
  exact ENNReal.ofReal_pos.mpr (div_pos (sub_pos.mpr hs) (mul_pos (by linarith) (by nlinarith)))

theorem pair_seven :
    (1 : ℝ≥0∞) / 6 ≤ dimH ((Exact 2 + Exact 7)ᶜ) := by
  have h := finite_bound (r := 2) (s := 7) le_rfl (by norm_num)
  rw [show Lower 2 7 = 1/6 by norm_num [Lower],ENNReal.ofReal_div_of_pos (by norm_num)] at h
  simpa using h

theorem pair_thirty :
    (169 : ℝ≥0∞) / 225 ≤ dimH ((Exact 2 + Exact 30)ᶜ) := by
  have h := finite_bound (r := 2) (s := 30) le_rfl (by norm_num)
  have h₂ : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]
  rw [show Lower 2 30 = 169/225 by norm_num [Lower,h₂],
    ENNReal.ofReal_div_of_pos (by norm_num)] at h
  simpa using h

theorem liouville_pair :
    dimH ((Exact 2 + {x : ℝ | Liouville x})ᶜ) = 1 := by
  have h := (bounds 2 le_rfl).2
  rw [← finite_agreement le_rfl]
  apply le_antisymm ((dimH_mono (subset_univ _)).trans_eq Real.dimH_univ)
  apply le_trans _ (dimH_mono (s := (Low 2 + {x : ℝ | Liouville x})ᶜ) ?_)
  · simpa using h
  · apply compl_subset_compl.mpr
    intro z hz
    obtain ⟨y,hy,x,hx,he⟩ := Set.mem_add.mp hz
    exact Set.mem_add.mpr ⟨y,⟨2,le_rfl,hy⟩,x,hx,he⟩

theorem order_four :
    ∃ F : Set ℝ, IsCompact F ∧ F ⊆ Exact 4 ∧ μH[1/4] F = ∞ ∧
      dimH F = (1 : ℝ≥0∞) / 4 ∧ (∀ s : ℝ, 8 < s → F ⊆ (Low 2 + High s)ᶜ) ∧
      F ⊆ (Low 2 + {x : ℝ | Liouville x})ᶜ := by
  obtain ⟨C,F,_,hc,_,hm,hd,hs,he⟩ := family 4 3 (by norm_num) (by norm_num)
  rw [show D 4 3 = 1/4 by norm_num [D]] at hd hm
  obtain ⟨hf,hi⟩ := hs 2 le_rfl (by norm_num)
  rw [← finite_agreement (r := 4) (by norm_num)]
  refine ⟨F,hc,he (by norm_num),hm,by simpa using hd,?_,hi⟩
  intro s h
  exact hf s (by linarith)

theorem answer : Agreement ∧ Matching ∧ Family ∧ Spectrum ∧ Bounds ∧ ¬FiniteConjecture :=
  ⟨agreement,matching,family,spectrum,bounds,finite_conjecture_false⟩

end Sumsets
