module

public import ScaleSpectrum

/-! Passing to the edges of the open range of admissible parameters. -/

public section
open Filter Set
open scoped ENNReal Pointwise Topology
namespace Sumsets

theorem endpoint_D {w : ℝ} (hw : 2 < w) : D w (w-1) = w⁻¹ := by
  unfold D
  rw [show 2*(w-1)-w = w-1-1 by ring, div_self (by linarith), one_div]

theorem finite_window {r s w θ : ℝ} (hr : 2 ≤ r) (hw : r < w) (hθ : w-1 ≤ θ)
    (h : r * (w-r + θ*r) < (w-r)*s) :
    ENNReal.ofReal (D w θ) ≤ dimH ((Low r + High s)ᶜ) := by
  obtain ⟨C,F,_,_,_,_,hd,he,_⟩ := family w θ (hr.trans_lt hw) hθ
  exact hd.ge.trans (dimH_mono ((he r hr hw).1 s h))

/-- Endpoint windows suffice for every s > r(r+1). -/
theorem first_bound {r s : ℝ} (hr : 2 ≤ r) (hs : r*(r+1) < s) :
    ENNReal.ofReal ((s-r*(r+1))/(r*(s-2*r))) ≤ dimH ((Low r + High s)ᶜ) := by
  let a := r * (s - 2*r) / (s - r*(r+1))
  have hg := sub_pos.mpr hs
  have ha : r ≤ a := by
    apply (le_div_iff₀ hg).mpr
    apply mul_le_mul_of_nonneg_left _ (by linarith : 0 ≤ r)
    nlinarith only [hr]
  have hp : 0 < a := by linarith
  have ht : Tendsto (fun w : ℝ => w⁻¹) (𝓝[>] a) (𝓝 a⁻¹) :=
    (continuousAt_inv₀ hp.ne').continuousWithinAt.tendsto
  rw [← inv_div]
  apply le_of_tendsto (ENNReal.tendsto_ofReal ht)
  filter_upwards [eventually_mem_nhdsWithin] with w hw
  have hw' := ha.trans_lt hw
  have hc := (div_lt_iff₀ hg).mp hw
  rw [← endpoint_D (hr.trans_lt hw')]
  exact finite_window hr hw' le_rfl (by linarith only [hc])

/-- The upper endpoint of θ is only used in a continuous limit. -/
theorem limiting_window {r s w θ : ℝ} (hr : 2 ≤ r) (hw : r < w) (hθ : w-1 < θ)
    (he : r * (w-r + θ*r) = (w-r)*s) :
    ENNReal.ofReal (D w θ) ≤ dimH ((Low r + High s)ᶜ) := by
  have hp : θ-1 ≠ 0 := by linarith
  have hc : ContinuousAt (fun u : ℝ => D w u) θ := by
    unfold D
    exact ((continuousAt_const.mul continuousAt_id |>.sub continuousAt_const).div
      (continuousAt_id.sub continuousAt_const) hp).div_const w
  have ht : Tendsto (fun u : ℝ => D w u) (𝓝[<] θ) (𝓝 (D w θ)) :=
    hc.continuousWithinAt.tendsto
  apply le_of_tendsto (ENNReal.tendsto_ofReal ht)
  filter_upwards [eventually_mem_nhdsWithin,
    (eventually_gt_nhds hθ).filter_mono nhdsWithin_le_nhds] with u hu hu'
  apply finite_window hr hw hu'.le
  rw [← he]
  have hr' : 0 < r := by linarith
  exact mul_lt_mul_of_pos_left (add_lt_add_right (mul_lt_mul_of_pos_right hu hr') _) hr'

private theorem infinite_fixed {r w : ℝ} (hr : 2 ≤ r) (hw : r < w) :
    ENNReal.ofReal (2/w) ≤ dimH ((Low r + {x : ℝ | Liouville x})ᶜ) := by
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
  obtain ⟨C,F,_,_,_,_,hd,he,_⟩ := family w θ (hr.trans_lt hw) hθ
  exact hd.ge.trans (dimH_mono (he r hr hw).2)

theorem infinite_bound {r : ℝ} (hr : 2 ≤ r) :
    ENNReal.ofReal (2/r) ≤ dimH ((Low r + {x : ℝ | Liouville x})ᶜ) := by
  have ht : Tendsto (fun w : ℝ => 2/w) (𝓝[>] r) (𝓝 (2/r)) :=
    (continuousAt_const.div continuousAt_id (by change r ≠ 0; linarith)).continuousWithinAt.tendsto
  apply le_of_tendsto (ENNReal.tendsto_ofReal ht)
  exact eventually_mem_nhdsWithin.mono fun _ h => infinite_fixed hr h

/-- A choice in the interior for s > 2r². With m = √(2r) and
n = √(a(r-2)+1), the limiting rate satisfies θ-1 = n w/m. -/
theorem second_bound {r s : ℝ} (hr : 2 ≤ r) (hs : 2*r^2 < s) :
    ENNReal.ofReal (Lower r s) ≤ dimH ((Low r + High s)ᶜ) := by
  let a := (s-r)/r^2
  let m := Real.sqrt (2*r)
  let n := Real.sqrt (a*(r-2)+1)
  have hr' : 0 < r := by linarith
  have ha : 1 < a := (lt_div_iff₀ (by positivity)).mpr (by nlinarith)
  have ha' : 0 < a := by linarith
  have he : a*r^2 = s-r := div_mul_cancel₀ _ (by positivity)
  have ht : 0 < a*r-2*r+1 := by
    apply pos_of_mul_pos_left _ hr'.le
    linarith only [he,hs]
  have hn : 0 < a*(r-2)+1 := by nlinarith
  have hm : 0 < m := Real.sqrt_pos.2 (by linarith)
  have hn' : 0 < n := Real.sqrt_pos.2 hn
  have hm2 : m^2 = 2*r := Real.sq_sqrt (by linarith)
  have hn2 : n^2 = a*(r-2)+1 := Real.sq_sqrt hn.le
  have hb : 0 < 2*a-1 := by linarith
  have hu : n < (a-1)*m := by
    have hg : ((a-1)*m)^2 - n^2 = (2*a-1)*(a*r-2*r+1) := by
      rw [mul_pow,hm2,hn2]
      ring
    have hh := sub_pos.mp (hg.trans_gt (mul_pos hb ht))
    exact lt_of_pow_lt_pow_left₀ 2 (by have := sub_pos.mpr ha; positivity) hh
  let P := a*m+n
  let w := m*P/(2*a-1)
  let θ := 1+n*P/(2*a-1)
  have hp : 0 < P := by unfold P; positivity
  have hw : r < w := by
    apply (lt_div_iff₀ hb).mpr
    unfold P
    nlinarith only [congrArg (a * ·) hm2, mul_pos hm hn', hr']
  have hw₁ : w*(2*a-1) = m*(a*m+n) := div_mul_cancel₀ _ hb.ne'
  have ht₁ : (θ-1)*(2*a-1) = n*(a*m+n) := by
    unfold θ P
    rw [add_sub_cancel_left]
    exact div_mul_cancel₀ _ hb.ne'
  have hgap : w-1 < θ := by
    have hsub : θ-(w-1) = n*((a-1)*m-n)/(2*a-1) := by
      rw [eq_div_iff hb.ne']
      linear_combination ht₁ - hw₁ - a*hm2 + 2*hn2
    exact sub_pos.mp (hsub.trans_gt (div_pos (mul_pos hn' (sub_pos.mpr hu)) hb))
  have hθ : θ = a*(w-r) := by
    apply mul_right_cancel₀ hb.ne'
    linear_combination ht₁ - a*hw₁ - a^2*hm2 + hn2
  have hlo : Lower r s = D w θ := by
    have h₁ : (a*m-n)/(a*r+1) = (2*a-1)/P := by
      rw [div_eq_div_iff (by positivity) hp.ne']
      unfold P
      linear_combination a^2*hm2 - hn2
    have h₂ : 2*θ-w = m*n := by
      unfold θ w P
      field_simp
      linear_combination -a*hm2 + 2*hn2
    have h₃ : θ-1 = n*P/(2*a-1) := by unfold θ; ring
    simp only [Lower,ite_eq_right (not_le.mpr hs)]
    change ((a*m-n)/(a*r+1))^2 = _
    rw [h₁,D,h₂,h₃]
    unfold w
    field_simp
  rw [hlo]
  apply limiting_window hr hw hgap
  rw [hθ]
  linear_combination (w-r)*he

theorem bounds : Bounds := by
  intro r hr
  refine ⟨fun s hs => ?_,infinite_bound hr⟩
  by_cases h : s ≤ 2*r^2
  · simpa only [Lower,ite_eq_left h] using first_bound hr hs
  exact second_bound hr (lt_of_not_ge h)

end Sumsets
