module

public import ProductPackingLower

/-! An upper bound for the packing premeasure of a bounded set. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped Pointwise ENNReal Topology MeasureTheory
namespace Sumsets.Packing

variable {A : Set ℝ} {a b d δ : ℝ} {F : Finset ℝ} {h : ℝ → ℝ}

theorem length_bound (hA : A ⊆ Ioo a b) (hab : a < b) (hδ : δ ≤ 1)
    (hv : valid A δ F h) : ∑ x ∈ F, h x ≤ b-a+2 := by
  have sub : (⋃ x ∈ F, interval x (h x)) ⊆ Ioo (a-1) (b+1) := by
    intro z hz
    obtain ⟨x,hx,hl,hr⟩ := mem_iUnion₂.mp hz
    obtain ⟨hu,hw⟩ := hA (hv.1 hx)
    have hi := (hv.2.1 x hx).2
    exact ⟨by linarith,by linarith⟩
  apply (ENNReal.ofReal_le_ofReal_iff (by linarith : 0 ≤ b-a+2)).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun x hx => (hv.2.1 x hx).1.le)]
  calc
    _ = ∑ x ∈ F, volume (interval x (h x)) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [interval,Real.volume_Ioo]
      congr 1
      ring
    _ = volume (⋃ x ∈ F, interval x (h x)) :=
      (measure_biUnion_finset hv.2.2 (fun _ _ => measurableSet_Ioo)).symm
    _ ≤ volume (Ioo (a-1) (b+1)) := measure_mono sub
    _ = _ := by rw [Real.volume_Ioo]; congr 1; ring

theorem content_bound (hA : A ⊆ Ioo a b) (hab : a < b) (hd : 1 < d) (hn : 0 < δ) (hδ : δ ≤ 1) :
    content d δ A ≤ ENNReal.ofReal ((b-a+2)*δ^(d-1)) := by
  refine iSup_le fun F => iSup_le fun h => iSup_le fun hv => ENNReal.ofReal_le_ofReal ?_
  calc
    _ ≤ ∑ x ∈ F, h x * δ^(d-1) := by
      apply Finset.sum_le_sum
      intro x hx
      obtain ⟨hp,hq⟩ := hv.2.1 x hx
      have e : (h x)^d = h x * (h x)^(d-1) := by
        conv_lhs => rw [show d = 1+(d-1) by ring,Real.rpow_add hp,Real.rpow_one]
      rw [e]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hp.le hq (by linarith)) hp.le
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (length_bound hA hab hδ hv) (by positivity)

theorem pre_zero (hA : A ⊆ Ioo a b) (hab : a < b) (hd : 1 < d) : pre d A = 0 := by
  have tend := ENNReal.tendsto_ofReal ((power_zero (sub_pos.mpr hd)).const_mul (b-a+2))
  rw [mul_zero,ENNReal.ofReal_zero] at tend
  refine eq_bot_iff.mpr (ge_of_tendsto tend ?_)
  filter_upwards [eventually_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Iic_mem_nhds (zero_lt_one' ℝ))] with δ hδ hδ'
  exact iInf_le_of_le δ (iInf_le_of_le (show 0 < δ from hδ) (content_bound hA hab hd hδ hδ'))

theorem mass_zero (hA : A ⊆ Ioo a b) (hab : a < b) (hd : 1 < d) : mass d A = 0 := by
  have hcov : A ⊆ ⋃ _n : ℕ, A := fun _ hx => mem_iUnion.mpr ⟨0,hx⟩
  refine eq_bot_iff.mpr (iInf_le_of_le (fun _ => A) (iInf_le_of_le hcov ?_))
  simp [pre_zero hA hab hd]

end Sumsets.Packing
