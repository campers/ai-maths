module

public import SpectrumExtract

/-! Count only histories that arise as records for the least argument. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra
open Sumsets.Node Sumsets.MulGrid

variable {T L S U : ℕ → ℝ} {l M x d z W D : ℝ}

open History Record

variable {I : Set ℝ} {a : ℝ → ℝ}

theorem upper_from_records {A : ℝ≥0∞} (h : First W I a x)
    (hm : ∀ T L S e, Template W I a T L S → Low (rate T S) e →
      (∀ d : ℝ, 0 ≤ d → d < a x → ∀ᶠ i in atTop, x+d*L i ≤ T i) →
      ENNReal.ofReal e ≤ A) :
    dimH (levels W I a) ≤ A := by
  apply dimH_le
  intro d hd
  by_contra! hlt
  have hA := ne_top_of_lt hlt
  have he := (ENNReal.toReal_lt_toReal hA (ENNReal.coe_ne_top (r:=d))).mpr hlt
  rw [ENNReal.coe_toReal] at he
  obtain ⟨b,hb,hb'⟩ := exists_between he
  have hs : levels W I a ⊆ cheap (1+a x/2) b := by
    intro z hz
    obtain ⟨p,T,L,S,e,ht,hr,hf,hu⟩ := extract h hz
    have hx := (ENNReal.ofReal_le_iff_le_toReal hA).mp (hm T L S e hr hf hu)
    exact ⟨p,T,L,S,ht,hr.2.2.2.2.1,hf.2 b (hx.trans_lt hb)⟩
  have hp := ENNReal.toReal_nonneg.trans hb.le
  have hl := lt_add_of_pos_right (1:ℝ) (half_pos h.2.2.2.1)
  exact ((ENNReal.ofReal_lt_coe_iff hp).mpr hb').not_ge
    ((le_dimH_of_hausdorffMeasure_eq_top hd).trans ((dimH_mono hs).trans (dim_cheap hl hp)))

theorem variational : Variational := by
  intro W I a x h
  have ha : ∃ y ∈ I, 0 < a y := ⟨x,h.1,h.2.2.2.1⟩
  constructor
  · constructor
    · rintro ⟨z,hz⟩
      obtain ⟨_,T,L,S,e,_,hr,hf,_⟩ := extract h hz
      exact ⟨e,T,L,S,hr,hf⟩
    rintro ⟨e,he⟩
    exact ((local_lower W I a ha e he).2 0 1 zero_lt_one).1.mono inter_subset_left
  refine le_antisymm (upper_from_records h ?_) ?_
  · intro T L S e ht hf _
    exact le_iSup₂_of_le e (show e ∈ Rates W I a from ⟨T,L,S,ht,hf⟩) le_rfl
  refine iSup₂_le fun d hd => ?_
  exact ((local_lower W I a ha d hd).2 0 1 zero_lt_one).2.trans (dimH_mono inter_subset_left)

end Sumsets.Spectra
