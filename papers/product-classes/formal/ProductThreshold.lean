module

import all LinkDimension
public import ProductWindow
public import ProductTargetQuestion

/-! A strict threshold and the upper dimension at a fixed target order. -/

public section
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.MulGrid
open Sumsets.Back

variable {z r s u a w θ v : ℝ}

theorem missed_finite (hr : 2 ≤ r) (hw : 2 ≤ w) (hs : r ≤ s) :
    Exact w \ (Exact r * Exact s) = Exact w ∩ Obstruction r s := by
  rw [sdiff_eq,((product_criterion r hr).1 s hs).1,inter_union_distrib_left]
  have hd : Exact w ∩ {0} = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hx,h⟩
    exact (class_irrational (finite_class hw) hx).ne_zero h
  rw [hd,empty_union]

theorem rate_mono (hw : r < w) (hr : 2 ≤ r) (hu : u < s) : Rate r u w < Rate r s w := by
  have hp : 0 < r := by linarith
  exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_right (by linarith) (by positivity))
    (sub_pos.mpr hw)

theorem rate_data (hr : 2 ≤ r) (hw : 2 ≤ w) (hs : r ≤ s) (h : w-1 < Rate r s w) :
    r < w ∧ r*(r+1) < s ∧ Back.start r ((s-r)/r^2) < w := by
  unfold Rate at h
  have hp : 0 < r := by linarith
  have ha : 0 ≤ (s-r)/r^2 := div_nonneg (sub_nonneg.mpr hs) (by positivity)
  have h₁ : r < w := by
    by_contra! he
    linarith only [h,hw,mul_nonpos_of_nonneg_of_nonpos ha (sub_nonpos.mpr he)]
  have h₂ : 1 < (s-r)/r^2 := by
    apply lt_of_mul_lt_mul_right _ (sub_nonneg.mpr h₁.le)
    linarith only [h,hr]
  have h₃ := (lt_div_iff₀ (by positivity : 0 < r^2)).mp h₂
  refine ⟨h₁,by nlinarith only [h₃],?_⟩
  rw [Back.start,div_lt_iff₀ (sub_pos.mpr h₂)]
  linarith only [h]

theorem before_top (hr : 2 ≤ r) (hw : 2 ≤ w) (hz : z ∈ Exact w) (h : z ∈ Obstruction r s) :
    r*(r+1) < s ∧ w-1 ≤ Rate r s w := by
  have hs : r < s := by
    obtain ⟨t,K,ht,hk,hs,_⟩ := h
    linarith only [ht,hs,mul_pos (by linarith : 0 < t) hk]
  have hi := class_irrational (finite_class hw) hz
  have hu : r*(r+1) < s := by
    by_contra! hh
    rw [obstruction_low hr hs hh] at h
    exact h hi
  have ha := (adata hr hu rfl).1
  have hm := start_le hr ha hi (obstruction_link hr hs rfl h) hz
  rw [Back.start,div_le_iff₀ (sub_pos.mpr ha)] at hm
  refine ⟨hu,?_⟩
  unfold Rate
  linarith only [hm]

theorem strict_rate (hr : 2 ≤ r) (hw : 2 ≤ w) (hz : z ∈ Exact w)
    (h : z ∈ Obstruction r s) : w-1 < Rate r s w := by
  obtain ⟨t,K,ht,hk,hs,hb⟩ := h
  obtain ⟨u,hu,hu'⟩ := exists_between hs
  have hh : z ∈ Obstruction r u := ⟨t,K,ht,hk,hu,hb⟩
  obtain ⟨hh₁,hh₂⟩ := before_top hr hw hz hh
  have hw' := (start_gt hr (adata hr hh₁ rfl).1).trans_le
    (start_le hr (adata hr hh₁ rfl).1 (class_irrational (finite_class hw) hz)
      (obstruction_link hr (by nlinarith : r < u) rfl hh) hz)
  exact hh₂.trans_lt (rate_mono hw' hr hu')

theorem low_inclusion (hr : 2 ≤ r) (hw : 2 ≤ w) (hs : r ≤ s)
    (h : Rate r s w ≤ w-1) : Exact w ⊆ Exact r * Exact s := by
  intro z hz
  by_contra hn
  have he : z ∈ Exact w \ (Exact r * Exact s) := ⟨hz,hn⟩
  rw [missed_finite hr hw hs] at he
  exact h.not_gt (strict_rate hr hw hz he.2)

theorem D_pos (hw : 2 < w) (hθ : w-1 ≤ θ) : 0 < D w θ := by
  unfold D
  exact div_pos (div_pos (by linarith) (by linarith)) (by linarith)

theorem D_lt (hw : 2 < w) (hθ : w-1 ≤ θ) : D w θ < 2/w := by
  apply div_lt_div_of_pos_right _ (by linarith : 0 < w)
  exact (div_lt_iff₀ (by linarith : 0 < θ-1)).mpr (by linarith)

theorem D_strict (hw : 2 < w) (hθ : w-1 ≤ θ) (h : θ < v) : D w θ < D w v := by
  apply div_lt_div_of_pos_right _ (by linarith : 0 < w)
  rw [div_lt_div_iff₀ (by linarith : 0 < θ-1) (by linarith : 0 < v-1)]
  nlinarith only [mul_pos (sub_pos.mpr hw) (sub_pos.mpr h)]

theorem target_upper (hr : 2 ≤ r) (hw : 2 ≤ w) (hs : r ≤ s)
    (h : w-1 < Rate r s w) :
    dimH (Exact w ∩ Obstruction r s) ≤ ENNReal.ofReal (D w (Rate r s w)) := by
  obtain ⟨hw',hs',h₀⟩ := rate_data hr hw hs h
  let a := (s-r)/r^2
  have ha : 1 < a := (adata hr hs' rfl).1
  have hv := hr.trans_lt hw'
  have hd := D_pos hv h.le
  apply limit_dim hd.le
  intro U hu
  have hU := hd.trans hu
  have hc : β r a w/U < w := by
    rw [div_lt_iff₀ hU,mul_comm]
    exact (div_lt_iff₀ (by linarith : 0 < w)).mp hu
  obtain ⟨v,h₁,h₂⟩ := exists_between (max_lt hv hc)
  obtain ⟨hv',hvU⟩ := max_lt_iff.mp h₁
  rw [div_lt_iff₀ hU,mul_comm] at hvU
  have ht : ContinuousAt (β r a) w :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (denom hr ha h₀.le).ne'
  have hh := ht.eventually_lt (continuousAt_const (y := U*v)) hvU
  obtain ⟨V,hV,hV'⟩ := ((eventually_mem_nhdsWithin (s := Ioi w)).and
    (hh.filter_mono nhdsWithin_le_nhds)).exists
  change w < V at hV
  apply le_trans _ (slice_dim hr ha hv' (h₀.le.trans hV.le) hV')
  apply dimH_mono
  rintro z ⟨hz,hz'⟩
  have he : IsLUB (RationalOrders z) w := hz
  have hi := class_irrational (finite_class hw) hz
  obtain ⟨q,hq,hq',_⟩ := he.exists_between h₂
  have hm : 0 < v := by linarith
  exact ⟨hi,obstruction_link hr (by nlinarith : r < s) rfl hz',
    infinite_of_order hm (order_of_infinite (hm.trans hq') hq hq'),fun hh => hV.not_ge (he.1 hh)⟩

theorem target_null (hr : 2 ≤ r) (hw : 2 ≤ w) (hs : r ≤ s)
    (h : w-1 < Rate r s w) :
    μH[D w (Rate r s w)] (Exact w ∩ Obstruction r s) = 0 := by
  have h₁ := (rate_data hr hw hs h).1
  have h₂ := hr.trans_lt h₁
  have hd := D_pos h₂ h.le
  let I := {u : ℚ // r ≤ (u:ℝ) ∧ (u:ℝ) < s ∧ w-1 < Rate r u w}
  have he : Exact w ∩ Obstruction r s ⊆ ⋃ u : I, Exact w ∩ Obstruction r u.val := by
    rintro z ⟨hz,t,K,ht,hk,hu,hb⟩
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hu
    have hq₁ : r ≤ (q:ℝ) := by linarith only [hq,ht,mul_pos (by linarith : 0 < t) hk]
    have hq₂ : z ∈ Obstruction r q := ⟨t,K,ht,hk,hq,hb⟩
    exact mem_iUnion.mpr ⟨⟨q,hq₁,hq',strict_rate hr hw hz hq₂⟩,hz,hq₂⟩
  apply measure_mono_null he
  apply measure_iUnion_null
  intro q
  let d : ℝ≥0 := ⟨_,hd.le⟩
  apply hausdorffMeasure_of_dimH_lt (d := d)
  rw [← ENNReal.ofReal_coe_nnreal (p := d)]
  apply (target_upper hr hw q.property.1 q.property.2.2).trans_lt
  exact (ENNReal.ofReal_lt_ofReal_iff hd).mpr
    (D_strict h₂ q.property.2.2.le (rate_mono h₁ hr q.property.2.1))

end Sumsets.MulGrid
