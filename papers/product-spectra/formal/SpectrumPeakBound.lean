module

public import SpectrumPastLimit

/-! A rate ceiling at an upper limit of the accumulated cost. This avoids iterating the return inequality. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Duo

variable {W x y a b u v r t d g s e l M : ℝ} {T L S U : ℕ → ℝ}

namespace Test
variable (h : Test W x y a b T L S U)
include h

theorem peak_ineq (hg : High S g) (he : Low (rate T S) e) (hd : 0 < e) :
    a*(g+x-1) ≤ (g-a)*((2-g)/e-1-x) := by
  have hga := h.ok.g_pos.trans_le (h.peak_cost hg)
  have hε : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h₁ := (hε.const_sub a).mul (((hε.const_sub g).add_const x).sub_const 1)
  have h₂ := ((hε.const_add g).sub (hε.const_sub a)).mul
    (((((hε.const_sub g).const_sub 2).div (hε.const_sub e)
      (by linarith only [hd])).sub_const 1).sub_const x)
  simp only [sub_zero,add_zero] at h₁ h₂
  apply le_of_tendsto_of_tendsto h₁ h₂
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h.ok.ap),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)] with ε h₀ ha hv
  change 0 < ε at h₀
  change ε < a at ha
  change ε < e at hv
  have hs := (tendsto_add_atTop_nat 1).eventually (hg.1 _ (lt_add_of_pos_right g h₀))
  obtain ⟨n,hn,hm,hf,hc⟩ := ((hg.2 _ (sub_lt_self g h₀)).and_eventually
    (hs.and ((h.floor _ (sub_pos.mpr ha).le (sub_lt_self _ h₀)).and
      (he.1 _ (sub_lt_self _ h₀))))).exists
  change S (n+1) ≤ g+ε at hm
  have ht : T n ≤ (2-(g-ε))/(e-ε)-1 := by
    rw [le_sub_iff_add_le,le_div_iff₀ (sub_pos.mpr hv)]
    have hr := (le_div_iff₀ (show 0 < 1+T n by linarith only [(h.step n).1])).mp hc
    linarith only [hr,hn]
  change (a-ε)*(g-ε+x-1) ≤ (g+ε-(a-ε))*((2-(g-ε))/(e-ε)-1-x)
  have hw : g-ε+x-1 ≤ (g+ε-(a-ε))*L n := by
    linarith only [hn,h.past_step n hf,mul_le_mul_of_nonneg_right hm (h.pos n).le]
  have hl : (a-ε)*L n ≤ (2-(g-ε))/(e-ε)-1-x := by linarith only [hf,ht]
  linarith only [mul_le_mul_of_nonneg_left hw (sub_pos.mpr ha).le,
    mul_le_mul_of_nonneg_left hl (show 0 ≤ g+ε-(a-ε) by linarith only [hga,h₀])]

theorem max_rate (he : Low (rate T S) e) (hd : 0 < e) (hw : e ≤ value x a W) :
    e ≤ answer W x y a b := by
  obtain ⟨g,hg,hg'⟩ := h.peak
  let τ := inverse x a (visitCost W x y a b)
  let u := (2-g)/e-1
  have hga := h.ok.g_pos.trans_le (h.peak_cost hg)
  have h₁ : a*(g+x-1) ≤ (g-a)*(u-x) := h.peak_ineq hg he hd
  have h₂ : x+a < u := by
    apply lt_of_mul_lt_mul_left _ (sub_pos.mpr hga).le
    linarith only [h₁,mul_pos h.ok.ap h.ok.coeff]
  have h₃ : 1 < u := by linarith only [h₂,h.ok.base,h.ok.ap]
  have ht := h.ok.turn_one.trans_le h.ok.tau_ge
  have h₄ : (1+u)*e = 2-g := by
    unfold u
    field_simp
    ring
  refine le_min hw ?_
  rcases le_total τ u with hu|hu
  · apply (le_div_iff₀ (show 0 < 1+τ by linarith)).mpr
    rw [show cost x a τ = _ from h.ok.tau_eq]
    linarith only [h₄,h.peak_cost hg,mul_le_mul_of_nonneg_right hu hd.le]
  have hv : e ≤ value x a u := by
    rw [criterion h₂ h₃]
    linarith only [h₁,congrArg (· * (u-x-a)) h₄]
  exact between h₂ h₃ hu h.ok.tau_le hd.le hv hw

end Test
end Sumsets.Spectra.Duo
