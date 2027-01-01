module

public import ProductThreshold

/-! Exact dimension and critical nullity of all finite target orders. -/

public section
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.MulGrid
open Sumsets.Back

variable {z r s u a w θ v : ℝ}

theorem window_below {Y : Set ℝ} (hw : 2 < w) (hθ : w-1 ≤ θ)
    (h : ∀ C, 1 ≤ C → {z | Scales z w θ C} ⊆ Y) :
    ENNReal.ofReal (D w θ) ≤ dimH (Exact w ∩ Y) := by
  obtain ⟨C,hC,hF⟩ := exact_window hw hθ
  let d : ℝ≥0 := ⟨_,(D_pos hw hθ).le⟩
  rw [show D w θ = (d:ℝ) from rfl,ENNReal.ofReal_coe_nnreal]
  exact (le_dimH_of_hausdorffMeasure_eq_top (d := d) hF).trans
    (dimH_mono (inter_subset_inter_right _ (h C hC)))

theorem lower_on_rate (hr : 2 ≤ r) (hw : r < w) (hs : r ≤ s)
    (hθ : w-1 < Rate r s w) :
    ENNReal.ofReal (D w (Rate r s w)) ≤ dimH (Exact w ∩ Obstruction r s) := by
  let θ := Rate r s w
  have ht : w-1 < θ := hθ
  have he : r * (w-r + θ*r) = (w-r)*s := by
    have hp : 0 < r := by linarith
    unfold θ Rate
    field_simp
    ring
  have hp : θ-1 ≠ 0 := by linarith
  have hc : ContinuousAt (fun u : ℝ => D w u) θ := by
    unfold D
    exact ((continuousAt_const.mul continuousAt_id |>.sub continuousAt_const).div
      (continuousAt_id.sub continuousAt_const) hp).div_const w
  have hu : Tendsto (fun u : ℝ => D w u) (𝓝[<] θ) (𝓝 (D w θ)) :=
    hc.continuousWithinAt.tendsto
  apply le_of_tendsto (ENNReal.tendsto_ofReal hu)
  filter_upwards [eventually_mem_nhdsWithin,
    (eventually_gt_nhds ht).filter_mono nhdsWithin_le_nhds] with u h₁ h₂
  have hm : r * (w-r + u*r) < (w-r)*s := by
    rw [← he]
    have hp' : 0 < r := by linarith
    exact mul_lt_mul_of_pos_left (add_lt_add_right (mul_lt_mul_of_pos_right h₁ hp') _) hp'
  apply window_below (hr.trans_lt hw) h₂.le
  intro C hC
  rw [← ((membership r hr).1 s hs).2]
  exact (matching _ _ _ C (hr.trans_lt hw) (by linarith) hC (fun _ h => h) r hr hw).1 s hm

theorem level_finite (hr : 2 ≤ r) (hw : 2 ≤ w) (hs : r ≤ s)
    (h : w-1 < Rate r s w) :
    LevelSize (Exact r * Exact s) w (D w (Rate r s w)) := by
  have h₁ := (rate_data hr hw hs h).1
  rw [LevelSize,missed_finite hr hw hs]
  exact ⟨D_pos (hr.trans_lt h₁) h.le,le_antisymm (target_upper hr hw hs h)
    (lower_on_rate hr h₁ hs h),target_null hr hw hs h⟩

theorem level_strict (hr : 2 ≤ r) (hw : 2 ≤ w) (hs : r ≤ s) :
    dimH (Exact w \ (Exact r * Exact s)) < ENNReal.ofReal (2/w) := by
  have hp : 0 < 2/w := by
    have : 0 < w := by linarith
    positivity
  rcases lt_or_ge (w-1) (Rate r s w) with h|h
  · rw [(level_finite hr hw hs h).2.1]
    exact (ENNReal.ofReal_lt_ofReal_iff hp).mpr (D_lt
      (hr.trans_lt (rate_data hr hw hs h).1) h.le)
  rw [sdiff_eq_empty.mpr (low_inclusion hr hw hs h),dimH_empty]
  exact ENNReal.ofReal_pos.mpr hp

theorem level_infinite (hr : 2 ≤ r) (hw : r < w) :
    LevelSize (Exact r * {x | Liouville x}) w (2/w) := by
  have hw' := hr.trans hw.le
  have hp : 0 < w := by linarith
  let d : ℝ≥0 := ⟨2/w,by positivity⟩
  have h₀ : 0 < 2/w := by positivity
  have he : μH[2/w] (Exact w \ (Exact r * {x | Liouville x})) = 0 := by
    rw [sdiff_eq,ray_union hr,inter_iUnion]
    apply measure_iUnion_null
    intro n
    apply hausdorffMeasure_of_dimH_lt (d := d)
    rw [← ENNReal.ofReal_coe_nnreal (p := d),← sdiff_eq]
    exact level_strict hr hw' (by simp)
  refine ⟨h₀,le_antisymm ?_ ?_,he⟩
  · rw [show 2/w = (d:ℝ) from rfl,ENNReal.ofReal_coe_nnreal]
    exact dimH_le_of_hausdorffMeasure_ne_top (he.trans_ne ENNReal.zero_ne_top)
  rw [sdiff_eq,worst_compl hr]
  have ht : Tendsto (fun θ : ℝ => D w θ) atTop (𝓝 (2/w)) := by
    have hg : Tendsto (fun θ : ℝ => θ-1) atTop atTop := by
      apply tendsto_atTop.2
      intro u
      filter_upwards [eventually_ge_atTop (u+1)] with θ h
      linarith
    have hz := hg.const_div_atTop (w-2)
    have hh := ((tendsto_const_nhds (x := (2 : ℝ))).sub hz).div_const w
    rw [sub_zero] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop 1] with θ hθ
    change (2-(w-2)/(θ-1))/w = D w θ
    unfold D
    congr 1
    field_simp [ne_of_gt hθ, sub_ne_zero.mpr hθ.ne']
    ring
  apply le_of_tendsto (ENNReal.tendsto_ofReal ht)
  filter_upwards [eventually_ge_atTop (w-1)] with θ hθ
  apply window_below (hr.trans_lt hw) hθ
  intro C hC
  rw [← (membership r hr).2.2]
  exact (matching _ _ _ C (hr.trans_lt hw) (by linarith) hC (fun _ h => h) r hr hw).2

theorem level_failure {A : Set ℝ} {d : ℝ} (h : LevelSize A w d) : ¬ Exact w ⊆ A := by
  intro he
  have hh := h.2.1
  rw [sdiff_eq_empty.mpr he,dimH_empty] at hh
  exact (ENNReal.ofReal_pos.mpr h.1).ne hh

theorem target_spectrum : TargetSpectrum := by
  intro r w hr hw
  refine ⟨fun s hs => ⟨⟨?_,low_inclusion hr hw hs⟩,level_finite hr hw hs⟩,⟨?_,?_⟩,
    level_infinite hr⟩
  · intro hi
    exact le_of_not_gt (fun h => level_failure (level_finite hr hw hs h) hi)
  · intro hi
    exact le_of_not_gt (fun h => level_failure (level_infinite hr h) hi)
  exact contains_lower hr (Or.inl ⟨r,le_rfl,rfl⟩) (Or.inr rfl) hw

theorem universal_level (hw : 2 ≤ w) : μH[2/w] (Exact w \ UniversalProducts) = 0 := by
  rw [common_products.1]
  rcases eq_or_lt_of_le hw with he|he
  · rw [sdiff_eq_empty.mpr (((target_spectrum 2 w le_rfl hw).2.1).mpr he.ge),measure_empty]
  exact (level_infinite le_rfl he).2.2

end Sumsets.MulGrid
