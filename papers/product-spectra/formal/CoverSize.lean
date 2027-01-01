module

public import CoverCost

/-! Iterate the bin estimate at a fixed Hausdorff diameter cutoff, then
take the supremum as the cutoff tends to zero. -/

public section
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal Topology MeasureTheory
namespace Sumsets.Cover
namespace Budget

variable {w θ C d : ℝ} (p : Budget w θ C d)

private theorem diam (X a : ℝ) :
    Metric.ediam (Cell w θ C X a) ≤ ENNReal.ofReal (2/X^w) := by
  refine Metric.ediam_le fun x hx y hy => ?_
  rw [edist_dist,Real.dist_eq]
  apply ENNReal.ofReal_le_ofReal
  have he := hy.2
  rw [abs_sub_comm] at he
  linarith only [abs_sub_le x a y,hx.2,he,show 2/X^w = 1/X^w+1/X^w by ring]

private theorem sum_allowance (K : ℝ≥0∞) :
    ∑' j : ℕ, (2⁻¹ : ℝ≥0∞)^(j+1)*K = K := by
  simp_rw [pow_succ]
  rw [ENNReal.tsum_mul_right,ENNReal.tsum_mul_right,ENNReal.tsum_geometric_two,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_mul]

private theorem subdivision (μ : OuterMeasure ℝ) {X : ℝ} (hx : p.H ≤ X) (a : ℝ)
    (h : ∀ Y ≥ p.B*X, ∀ y : ℝ, μ (Cell w θ C Y y) ≤ ENNReal.ofReal ((2/Y^w)^d)) :
    μ (Cell w θ C X a) ≤ ENNReal.ofReal ((2/X^w)^d) := by
  have hx' := p.Hpos.trans_le hx
  have hb := p.Bpos
  apply (measure_mono (cover p.wpos (p.large.trans hx) p.base)).trans
  apply (measure_iUnion_le _).trans
  apply le_trans _ (sum_allowance _).le
  apply tsum_le_tsum
  intro j
  let Y := p.B^(j+1)*X
  change μ (group w θ C X a p.B Y) ≤ _
  unfold group
  split
  next hc =>
    have hy : p.B * X ≤ Y := by
      unfold Y
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left hb.le (one_le_pow₀ p.base.le)) hx'.le
    obtain ⟨S,hS,hs⟩ := packing a (L := p.B*Y) (by positivity : 0 < X^w)
    rw [← hS]
    have he := ENNReal.ofReal_le_ofReal (p.cost hx j rfl hc hs)
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
      one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat] at he
    apply le_trans _ he
    apply (measure_biUnion_finset_le S (fun y => Cell w θ C Y y)).trans
    have hh := Finset.sum_le_sum (s := S) (fun y _ => h Y hy y)
    rwa [Finset.sum_const,nsmul_eq_mul] at hh
  next => simp

private theorem cost_at_cutoff (ε : ℝ≥0∞) (he : 0 < ε) {X : ℝ} (hx : p.H ≤ X) (a : ℝ) :
    OuterMeasure.mkMetric'.pre (fun s : Set ℝ => Metric.ediam s ^ d) ε (Cell w θ C X a) ≤
    ENNReal.ofReal ((2/X^w)^d) := by
  have ht := ENNReal.tendsto_ofReal
    ((tendsto_rpow_atTop p.wpos).const_div_atTop 2)
  rw [ENNReal.ofReal_zero] at ht
  obtain ⟨M,hM⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds he))
  have hg := (tendsto_pow_atTop_atTop_of_one_lt p.base).atTop_mul_const p.Hpos
  obtain ⟨n,hn⟩ := (hg.eventually (eventually_ge_atTop M)).exists
  replace hn : M ≤ p.B^n*X := hn.trans (mul_le_mul_of_nonneg_left hx (by have := p.Bpos; positivity))
  induction n generalizing X a with
  | zero =>
    rw [pow_zero,one_mul] at hn
    refine (OuterMeasure.mkMetric'.pre_le ((diam X a).trans (hM X hn).le)).trans ?_
    have := p.Hpos.trans_le hx
    rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) p.hd.le]
    exact ENNReal.rpow_le_rpow (diam X a) p.hd.le
  | succ n ih =>
    apply p.subdivision _ hx a
    intro Y hy y
    have hY := (le_mul_of_one_le_left (p.Hpos.trans_le hx).le p.base.le).trans hy
    apply ih (hx.trans hY) y
    rw [pow_succ,mul_assoc] at hn
    exact hn.trans (mul_le_mul_of_nonneg_left hy (by have := p.Bpos; positivity))

theorem bounded (a : ℝ) :
    μH[d] (Cell w θ C p.H a) ≤ ENNReal.ofReal ((2/p.H^w)^d) := by
  rw [← Measure.toOuterMeasure_apply,hausdorffMeasure,Measure.mkMetric_toOuterMeasure]
  simp only [OuterMeasure.mkMetric,OuterMeasure.mkMetric', OuterMeasure.iSup_apply]
  exact iSup₂_le fun ε he => p.cost_at_cutoff ε he le_rfl a

end Budget

theorem upper {w θ C : ℝ} (hw : 2 < w) (hθ : w-1 ≤ θ) (hc : 1 ≤ C) :
    dimH {z | Scales z w θ C} ≤ ENNReal.ofReal ((2*θ-w)/(θ-1)/w) := by
  apply dimH_le
  intro d hd
  by_contra! h
  have hp := ENNReal.ofReal_le_coe.mp h.le
  obtain ⟨e,he,hed⟩ := exists_between (show (2*θ-w)/(θ-1)/w < (d : ℝ) by
    exact hp.lt_of_ne (by intro he; rw [he, ENNReal.ofReal_coe_nnreal] at h; exact h.false))
  obtain ⟨p'⟩ := Budget.exists_budget hw hθ hc he
  have hs' : {z | Scales z w θ C} ⊆ ⋃ a : ℚ, Cell w θ C p'.H a := by
    intro z hz
    have := p'.Hpos
    obtain ⟨a,ha⟩ := exists_rat_near z (by positivity : 0 < 1/p'.H^w)
    exact mem_iUnion.mpr ⟨a,hz,ha.le⟩
  have he' : μH[d] (⋃ a : ℚ, Cell w θ C p'.H a) = 0 := by
    apply measure_iUnion_null
    intro a
    exact (hausdorffMeasure_zero_or_top hed _).resolve_right
      ((p'.bounded a).trans_lt ENNReal.ofReal_lt_top).ne
  have hv := measure_mono (μ := μH[d]) hs'
  rw [hd,he'] at hv
  exact ENNReal.zero_ne_top (top_unique hv)

end Sumsets.Cover
