module

public import TrackOrders
public import StrictBound

/-!
The exact exceptional set, its Hausdorff dimension and its critical measure.
Counterexample.lean proves finite_conjecture_false independently of the converse.
-/

public section
noncomputable section
open Set
open scoped Pointwise ENNReal MeasureTheory
namespace Sumsets

theorem membership : Membership := by
  intro r hr
  constructor
  · intro s hs
    rw [← finite_agreement hr,← finite_agreement (hr.trans hs)]
    have h₁ : (W r + W s)ᶜ ⊆ Obstruction r s := by
      intro z hz
      by_contra hn
      exact hz (Sieve.represent hr hs hn)
    have h₂ : (Low r + High s)ᶜ ⊆ (W r + W s)ᶜ := by
      apply compl_subset_compl.mpr
      intro z hz
      obtain ⟨y,hy,x,hx,he⟩ := Set.mem_add.mp hz
      exact Set.mem_add.mpr ⟨y,⟨r,le_rfl,hy⟩,x,Or.inl ⟨s,le_rfl,hx⟩,he⟩
    exact ⟨Subset.antisymm h₁ ((blocks_mixed hr).trans h₂),
      Subset.antisymm (h₂.trans h₁) (blocks_mixed hr)⟩
  rw [← finite_agreement hr]
  have h₁ : (W r + {x | Liouville x})ᶜ ⊆ ObstructionInf r := by
    intro z hz
    by_contra hn
    exact hz (Sieve.represent_inf hr hn)
  have h₂ : (Low r + {x | Liouville x})ᶜ ⊆ (W r + {x | Liouville x})ᶜ := by
    apply compl_subset_compl.mpr
    intro z hz
    obtain ⟨y,hy,x,hx,he⟩ := Set.mem_add.mp hz
    exact Set.mem_add.mpr ⟨y,⟨r,le_rfl,hy⟩,x,hx,he⟩
  exact ⟨Subset.antisymm h₁ ((blocks_mixed_inf hr).trans h₂),
    Subset.antisymm (h₂.trans h₁) (blocks_mixed_inf hr)⟩

theorem classification : Classification := by
  intro r hr
  obtain ⟨h,h₁,h₂⟩ := membership r hr
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply compl_injective
    rw [(h r le_rfl).1,obstruction_equal hr,compl_univ]
  · intro s hs hu
    apply compl_injective
    rw [(h s hs.le).1,obstruction_low hr hs hu]
    rfl
  · intro s hs
    obtain ⟨he,hg⟩ := h s (by nlinarith)
    have hl := (bounds r hr).1 s hs
    rw [hg] at hl
    rw [he]
    exact ⟨le_antisymm (obstruction_dim hr hs) hl,Back.measure_zero hr hs⟩
  · have hl := (bounds r hr).2
    rw [h₂] at hl
    rw [h₁]
    exact le_antisymm (Back.obstruction_dim_inf hr) hl
  · rw [h₁]
    exact Back.measure_zero_inf hr

theorem seven_exact :
    dimH ((Exact 2 + Exact 7)ᶜ) = (1 : ℝ≥0∞)/6 := by
  have h := ((classification 2 le_rfl).2.2.1 7 (by norm_num)).1
  rw [show Lower 2 7 = 1/6 by norm_num [Lower],ENNReal.ofReal_div_of_pos (by norm_num)] at h
  simpa using h

theorem thirty_exact :
    dimH ((Exact 2 + Exact 30)ᶜ) = (169 : ℝ≥0∞)/225 := by
  have h := ((classification 2 le_rfl).2.2.1 30 (by norm_num)).1
  have h₂ : Real.sqrt 4 = 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]
  rw [show Lower 2 30 = 169/225 by norm_num [Lower,h₂],
    ENNReal.ofReal_div_of_pos (by norm_num)] at h
  simpa using h

theorem solution : Agreement ∧ Matching ∧ Family ∧ Spectrum ∧ Bounds ∧
    ¬FiniteConjecture ∧ Membership ∧ Classification :=
  ⟨agreement,matching,family,spectrum,bounds,finite_conjecture_false,membership,classification⟩

end Sumsets
