module

public import BlockMatching

/-! Strict dependence on the larger order and vanishing critical measure. -/

public section
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal MeasureTheory Pointwise
namespace Sumsets.Back

variable {r s a b u V : ℝ}

theorem attain (hr : 2 ≤ r) (hs : r*(r+1) < s) (he : a = (s-r)/r^2) :
    ∃ V, start r a ≤ V ∧ β r a V = Lower r s * V := by
  obtain ⟨ha,he'⟩ := adata hr hs he
  have hp : 0 < r := by linarith
  have ha' : 0 < a := by linarith
  rcases le_or_gt s (2*r^2) with hu|hu
  · have hq := (div_eq_iff (sub_pos.mpr ha).ne').mp
      (show (a*r-1)/(a-1) = start r a from rfl)
    have hl := (lower_left hr hs hu he).1
    have h₁ := hp.trans (start_gt hr ha)
    refine ⟨_,le_rfl,?_⟩
    rw [hl,one_div,inv_mul_cancel₀ h₁.ne',β,div_eq_iff (denom hr ha le_rfl).ne']
    linarith only [hq]
  let m := Real.sqrt (2*r)
  let n := Real.sqrt (a*(r-2)+1)
  let h := (a*m-n)/(a*r+1)
  have hm : m^2 = 2*r := Real.sq_sqrt (by linarith)
  have hn : n^2 = a*(r-2)+1 := Real.sq_sqrt (by nlinarith)
  have hm' : 0 < m := Real.sqrt_pos.2 (by linarith)
  have hn' : 0 < n := Real.sqrt_pos.2 (by nlinarith)
  have hg : 0 < a*r-2*r+1 := by
    apply pos_of_mul_pos_left _ hp.le
    linarith only [he',hu]
  have hb : 0 < 2*a-1 := by linarith
  have hq : ((a-1)*m)^2-n^2 = (2*a-1)*(a*r-2*r+1) := by
    rw [mul_pow,hm,hn]
    ring
  have h₁ : n < (a-1)*m := lt_of_pow_lt_pow_left₀ 2
    (mul_nonneg (sub_nonneg.mpr ha.le) hm'.le) (sub_pos.mp (hq.trans_gt (mul_pos hb hg)))
  let w := m*(a*m+n)/(2*a-1)
  have hw : start r a ≤ w := by
    unfold start w
    rw [div_le_div_iff₀ (sub_pos.mpr ha) hb]
    have h₂ := mul_nonneg hn'.le (sub_nonneg.mpr h₁.le)
    linear_combination h₂ + a*(1-a)*hm - hn
  refine ⟨w,hw,?_⟩
  have hp' : 0 < a*r+1 := by positivity
  have h₂ : h*w = m := by
    unfold h w
    rw [div_mul_div_comm,div_eq_iff (mul_pos hp' hb).ne']
    linear_combination m*a^2*hm - m*hn
  have h₃ : h^2*(a*r+1)-2*a*m*h+(2*a-1) = 0 := by
    unfold h
    field_simp
    linear_combination -a^2*hm + hn
  rw [Lower,ite_eq_right hu.not_ge,← he,β,div_eq_iff (denom hr ha hw).ne']
  change 2*(a*(w-r))-w = h^2*w*(a*(w-r)-1)
  have h₄ : h^2*w*(a*(w-r)-1)-(2*(a*(w-r))-w) = a*(h*w-m)^2 := by
    linear_combination -w*h₃ - a*hm
  rw [h₂,sub_self] at h₄
  linarith only [h₄]

theorem start_weaken (hr : 2 ≤ r) (ha : 1 < a) (hab : a < b)
    (hv : start r a ≤ V) : start r b ≤ V := by
  rw [start,div_le_iff₀ (sub_pos.mpr (ha.trans hab))]
  have he := mul_pos (sub_pos.mpr hab) (sub_pos.mpr ((start_gt hr ha).trans_le hv))
  linarith only [he,(div_le_iff₀ (sub_pos.mpr ha)).mp hv]

theorem strict (hr : 2 ≤ r) (hs : r*(r+1) < s) (hu : s < u) :
    Lower r s < Lower r u := by
  let a := (s-r)/r^2
  let b := (u-r)/r^2
  have hp : 0 < r := by linarith
  have ha : 1 < a := (adata hr hs rfl).1
  have hab : a < b := div_lt_div_of_pos_right (by linarith) (by positivity)
  obtain ⟨V,hv,hv'⟩ := attain hr hs rfl
  have hw := start_weaken hr ha hab hv
  have h₁ := (start_gt hr ha).trans_le hv
  apply lt_of_mul_lt_mul_right _ (hp.trans h₁).le
  rw [← hv']
  apply lt_of_lt_of_le _ (maximum hr (hs.trans hu) rfl hw)
  rw [β,β,div_lt_div_iff₀ (denom hr ha hv) (denom hr (ha.trans hab) hw)]
  have := mul_pos (mul_pos (sub_pos.mpr hab) (sub_pos.mpr h₁))
    (sub_pos.mpr (hr.trans_lt h₁))
  linarith only [this]

theorem below_infinite (hr : 2 ≤ r) (hs : r*(r+1) < s) : Lower r s < 2/r := by
  obtain ⟨V,hv,hv'⟩ := attain hr hs rfl
  have hp : 0 < r := by linarith
  have ha := (adata hr hs rfl).1
  have h₁ := (start_gt hr ha).trans_le hv
  apply lt_of_mul_lt_mul_right _ (hp.trans h₁).le
  rw [← hv']
  apply (beta_range hr ha hv).2.trans
  rw [div_mul_eq_mul_div,lt_div_iff₀ hp]
  linarith only [h₁]

theorem null (hr : 2 ≤ r) {D : ℝ} {Z : Set ℝ}
    (h : ∀ z ∈ Z, ∃ t K u : ℝ, r < t ∧ 0 < K ∧ Blocks z t K ∧
      t*(1+K) < u ∧ r*(r+1) < u ∧ ∀ s, r*(r+1) < s → s < u → Lower r s < D) :
    μH[D] Z = 0 := by
  let I := {u : ℚ // r*(r+1) < (u : ℝ) ∧ Lower r u < D}
  have hs : Z ⊆ ⋃ i : I, Obstruction r i.val := by
    intro z hz
    obtain ⟨t,K,u,ht,hk,hb,hu,hu',hg⟩ := h z hz
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (max_lt hu hu')
    obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hq
    exact mem_iUnion.mpr ⟨⟨q,h₂,hg _ h₂ hq'⟩,t,K,ht,hk,h₁,hb⟩
  refine measure_mono_null hs (measure_iUnion_null fun i => ?_)
  have hd := (lower_pos hr i.property.1).trans i.property.2
  let d : ℝ≥0 := ⟨D,hd.le⟩
  apply hausdorffMeasure_of_dimH_lt (d := d)
  rw [← ENNReal.ofReal_coe_nnreal (p := d)]
  apply (obstruction_dim hr i.property.1).trans_lt
  exact (ENNReal.ofReal_lt_ofReal_iff hd).mpr i.property.2

theorem measure_zero (hr : 2 ≤ r) (hs : r*(r+1)<s) :
    μH[Lower r s] (Obstruction r s) = 0 := by
  apply null hr
  rintro z ⟨t,K,ht,hk,hs',hb⟩
  exact ⟨t,K,s,ht,hk,hb,hs',hs,fun _ hl hu => strict hr hl hu⟩

theorem measure_zero_inf (hr : 2 ≤ r) : μH[2/r] (ObstructionInf r) = 0 := by
  apply null hr
  rintro z ⟨t,K,ht,hk,hb⟩
  obtain ⟨u,hu⟩ := exists_gt (max (t*(1+K)) (r*(r+1)))
  exact ⟨t,K,u,ht,hk,hb,(max_lt_iff.mp hu).1,(max_lt_iff.mp hu).2,
    fun _ hl _ => below_infinite hr hl⟩

theorem obstruction_dim_inf (hr : 2 ≤ r) :
    dimH (ObstructionInf r) ≤ ENNReal.ofReal (2/r) := by
  let d : ℝ≥0 := ⟨2/r,div_nonneg (by norm_num) (by linarith)⟩
  have hm : μH[(d : ℝ)] (ObstructionInf r) = 0 := measure_zero_inf hr
  rw [show 2/r = (d : ℝ) from rfl,ENNReal.ofReal_coe_nnreal]
  exact dimH_le_of_hausdorffMeasure_ne_top (hm.trans_ne ENNReal.zero_ne_top)

end Sumsets.Back
