module

public import ProductUniform

/-! At every large scale a uniform approximant can be chosen with a suitable denominator. -/

public section
noncomputable section
open Set Filter
open scoped Topology
namespace Sumsets.MulGrid
open Sumsets.Sieve Sumsets.Node

open MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal MeasureTheory Pointwise
open Sumsets.Back

variable {r s d z a b : ℝ} {A B : Set ℝ} {t u e X : ℝ}

theorem first_close (hr : 2 ≤ r) (hd : 0 < d) (hz : Irrational z) (h : Linked z r d)
    (X : ℝ) :
    ∃ q : ℚ, X ≤ (q.den:ℝ) ∧ |z-(q:ℝ)| ≤ 1/(4*(q.den:ℝ)^2) ∧
    ∀ b : ℚ, (b.den:ℝ) < q.den → |z-(b:ℝ)| ≤ 1/(4*(b.den:ℝ)^2) → (b.den:ℝ) < X := by
  classical
  have ht := (tendsto_rpow_atTop hd).eventually (eventually_ge_atTop 4)
  let p (n : ℕ) := ∃ q : ℚ, q.den = n ∧ X ≤ (q.den:ℝ) ∧
    |z-(q:ℝ)| ≤ 1/(4*(q.den:ℝ)^2)
  have hex : ∃ n, p n := by
    obtain ⟨Y,⟨q,hq⟩,h₁,h₂⟩ := ((show ∀ᶠ Y in atTop, ∃ q, Link z r d Y q from h).and
      ((large (by linarith : 0 ≤ r) hd hz X).and ht)).exists
    exact ⟨q.den,q,rfl,(h₁ q hq).le,close h₂ hr hq⟩
  obtain ⟨q,he,hq,hclose⟩ := Nat.find_spec hex
  refine ⟨q,hq,hclose,?_⟩
  intro b hb hbc
  by_contra! hbe
  have hh := Nat.find_min' hex (show p b.den from ⟨b,rfl,hbe,hbc⟩)
  exact hb.not_ge (Nat.cast_le.mpr (he.le.trans hh))

theorem low_denominator {b q : ℚ} (hb : Link z r d (q.den:ℝ) b)
    (hclose : |z-(q:ℝ)| ≤ 1/(4*(q.den:ℝ)^2)) :
    (b.den:ℝ)^(r-1) ≤ 2*(q.den:ℝ)^(1-d) := by
  have hh := (parent hb le_rfl hclose).1.trans hb.2
  have hp := pos b
  have hp' := pos q
  rw [Real.rpow_sub hp,Real.rpow_one,Real.rpow_sub hp',Real.rpow_one]
  field_simp at hh ⊢
  linarith only [hh]

theorem next_close (hr : 2 ≤ r) (hd : 0 < d) (hz : Irrational z) (h : Linked z r d) :
    ∀ᶠ X : ℝ in atTop, ∃ Q : ℝ, X ≤ Q ∧ ∃ b : ℚ,
      (b.den:ℝ) < X ∧ Link z r d Q b ∧ (b.den:ℝ)^(r-1) ≤ 2*Q^(1-d) := by
  obtain ⟨L,hL⟩ := eventually_atTop.1 h
  have ht := (tendsto_rpow_atTop hd).eventually (eventually_ge_atTop 4)
  obtain ⟨T,hT⟩ := eventually_atTop.1 ht
  filter_upwards [eventually_ge_atTop L,eventually_ge_atTop T] with X hl ht'
  obtain ⟨q,hq,hclose,hm⟩ := first_close hr hd hz h X
  obtain ⟨b,hb⟩ := hL q.den (hl.trans hq)
  exact ⟨q.den,hq,b,hm b hb.1 (close (hT _ (ht'.trans hq)) hr hb),hb,low_denominator hb hclose⟩

theorem move_right (hr : 2 ≤ r) (ht : r ≤ t) (hd : 0 < d) (hz : Irrational z)
    (h : Linked z r d) (he : 0 < e)
    (hu : e < 1-(t-1)*(1-d)/(r-1)) : Linked z t e := by
  let k := (t-r)/(r-1)
  have h₁ : 0 < r-1 := by linarith
  have hk : 0 ≤ k := div_nonneg (sub_nonneg.mpr ht) h₁.le
  have h₂ : 0 < d-(e+(1-d)*k) := by
    have hh : e + (t-1)*(1-d)/(r-1) < 1 := by linarith
    have hu' := (div_lt_iff₀ h₁).mp (show (t-1)*(1-d)/(r-1) < 1-e by linarith)
    unfold k
    field_simp
    linarith only [hu']
  have he' := (tendsto_rpow_atTop h₂).eventually (eventually_ge_atTop ((2:ℝ)^k))
  obtain ⟨M,hm⟩ := eventually_atTop.1 he'
  filter_upwards [next_close hr hd hz h,eventually_ge_atTop M,eventually_gt_atTop 1]
    with X hh hM hx
  obtain ⟨Q,hq,b,hb,hlink,hsmall⟩ := hh
  have hQ : 0 < Q := by linarith
  have hp := pos b
  have h₃ := hm Q (hM.trans hq)
  rw [Real.rpow_sub hQ,le_div_iff₀' (by positivity),Real.rpow_add hQ] at h₃
  have h₄ := Real.rpow_le_rpow (by positivity) hsmall hk
  rw [← Real.rpow_mul hp.le,show (r-1)*k = t-r from mul_div_cancel₀ _ h₁.ne',
    Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_mul hQ.le] at h₄
  refine ⟨b,hb,hlink.2.trans (one_div_le_one_div_of_le (by positivity) ?_)⟩
  rw [show (b.den:ℝ)^t = (b.den:ℝ)^(t-r)*(b.den:ℝ)^r by
    rw [← Real.rpow_add hp,sub_add_cancel],← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply le_trans (mul_le_mul (Real.rpow_le_rpow (by linarith) hq he.le) h₄
    (by positivity) (by positivity))
  linarith only [h₃]


theorem move_left {V : ℝ} (hr : 2 ≤ r) (ht : r ≤ t) (hd : 0 < d) (hz : Irrational z)
    (h : Linked z t d) (hv : t < V) (ho : V ∉ RationalOrders z) :
    Linked z r (d + d/(V-t)*(t-r)) := by
  filter_upwards [h,scale_floor (by linarith : 0 ≤ t) hd hz hv ho,eventually_gt_atTop 1]
    with X hh hg hx
  obtain ⟨b,hb⟩ := hh
  have hX : 0 < X := by linarith
  have hq := pos b
  have h₁ := Real.rpow_le_rpow (by positivity) (hg b hb) (sub_nonneg.mpr ht)
  refine ⟨b,hb.1,hb.2.trans (one_div_le_one_div_of_le (by positivity) ?_)⟩
  rw [Real.rpow_add hX,Real.rpow_mul hX.le,mul_assoc,
    show (b.den:ℝ)^t = (b.den:ℝ)^(t-r)*(b.den:ℝ)^r by
      rw [← Real.rpow_add hq,sub_add_cancel]]
  gcongr

theorem uniform_fall (hr : 2 ≤ r) (ht : r ≤ t) (hz : Irrational z) :
    uniformOrder z t ≤ uniformOrder z r := by
  obtain ⟨h₁,h₂,_⟩ := uniform_lub hz hr
  apply (uniform_lub hz (hr.trans ht)).1.2
  rintro d (rfl|⟨hd,h⟩)
  · exact h₂
  refine h₁.1 (Or.inr ⟨hd,?_⟩)
  filter_upwards [h,eventually_gt_atTop 1] with X hh hx
  obtain ⟨b,hb,ha⟩ := hh
  have hp := pos b
  refine ⟨b,hb,ha.trans (one_div_le_one_div_of_le (by positivity) ?_)⟩
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (Back.den b) ht) (by positivity)

theorem uniform_slope (hr : 2 ≤ r) (ht : r ≤ t) (hz : Irrational z) :
    (1-uniformOrder z t)/(t-1) ≤ (1-uniformOrder z r)/(r-1) := by
  have hr' : 0 < r-1 := by linarith
  have ht' : 0 < t-1 := by linarith
  obtain ⟨h₁,h₂,_⟩ := uniform_lub hz (hr.trans ht)
  rw [div_le_div_iff₀ ht' hr']
  suffices hh : uniformOrder z r ≤ 1 - (1-uniformOrder z t)*(r-1)/(t-1) by
    linarith only [(div_le_iff₀ ht').mp (show (1-uniformOrder z t)*(r-1)/(t-1) ≤
      1-uniformOrder z r by linarith)]
  apply (uniform_lub hz hr).1.2
  rintro d (rfl|⟨hd,h⟩)
  · rw [le_sub_comm,sub_zero,div_le_iff₀ ht']
    nlinarith
  rw [le_sub_comm,div_le_iff₀ ht']
  by_contra! hh
  have he : uniformOrder z t < 1-(t-1)*(1-d)/(r-1) := by
    rw [lt_sub_comm,div_lt_iff₀ hr']
    linarith only [hh]
  obtain ⟨e,he',he''⟩ := exists_between he
  have hp := h₂.trans_lt he'
  exact he'.not_ge (h₁.1 (Or.inr ⟨hp,move_right hr ht hd hz h hp he''⟩))


theorem uniform_cap {w : ℝ} (hr : 2 ≤ r) (hw : r < w) (hz : z ∈ Exact w) :
    uniformOrder z r ≤ (w-r)/(w-1) := by
  have hi := (finite_agreement (hr.trans hw.le) ▸ hz : z ∈ W w).1
  have hp : 0 < w-1 := by linarith
  apply (uniform_lub hi hr).1.2
  rintro d (rfl|⟨hd,h⟩)
  · exact div_nonneg (sub_pos.mpr hw).le hp.le
  rw [le_div_iff₀ hp]
  have H : d*(r-1) ≤ (1-d)*(w-r) := by
    have hh : Tendsto (fun V : ℝ => (1-d)*(V-r)) (𝓝[>] w) (𝓝 ((1-d)*(w-r))) :=
      (continuousWithinAt_const.mul (continuousWithinAt_id.sub continuousWithinAt_const))
    apply ge_of_tendsto hh
    filter_upwards [self_mem_nhdsWithin] with V hv
    exact bound_order hr hd hi h (hw.trans hv) (fun ho => (show w < V from hv).not_ge
      ((show IsLUB _ w from hz).1 ho))
  linarith

theorem uniform_ratio {w : ℝ} (hr : 2 ≤ r) (ht : r ≤ t) (hw : t < w)
    (hz : z ∈ Exact w) :
    uniformOrder z t/(w-t) ≤ uniformOrder z r/(w-r) := by
  have hi := (finite_agreement ((hr.trans ht).trans hw.le) ▸ hz : z ∈ W w).1
  obtain ⟨h₁,h₂,_⟩ := uniform_lub hi hr
  have hp : 0 < w-r := by linarith
  rw [div_le_div_iff₀ (sub_pos.mpr hw) hp,← le_div_iff₀ hp]
  apply (uniform_lub hi (hr.trans ht)).1.2
  rintro d (rfl|⟨hd,h⟩)
  · exact div_nonneg (mul_nonneg h₂ (sub_pos.mpr hw).le) hp.le
  rw [le_div_iff₀ hp]
  have hh : Tendsto (fun V : ℝ => d*(V-r) - uniformOrder z r*(V-t)) (𝓝[>] w)
      (𝓝 (d*(w-r)-uniformOrder z r*(w-t))) :=
    (continuousWithinAt_const.mul (continuousWithinAt_id.sub continuousWithinAt_const)).sub
      (continuousWithinAt_const.mul (continuousWithinAt_id.sub continuousWithinAt_const))
  apply sub_nonpos.mp
  apply le_of_tendsto hh
  filter_upwards [self_mem_nhdsWithin] with V hv
  have huv := hw.trans (show w < V from hv)
  have hp' : 0 < V-t := sub_pos.mpr huv
  have hd' : 0 < d + d/(V-t)*(t-r) := by
    exact add_pos_of_pos_of_nonneg hd (mul_nonneg (div_pos hd hp').le (sub_nonneg.mpr ht))
  have hh' := h₁.1 (Or.inr ⟨hd', move_left hr ht hd hi h huv
    (fun ho => (show w < V from hv).not_ge ((show IsLUB _ w from hz).1 ho))⟩)
  field_simp at hh'
  linarith only [hh']

theorem uniform_bounds : UniformBounds := by
  refine ⟨fun _ _ _ hi hr ht => ⟨uniform_fall hr ht hi,uniform_slope hr ht hi⟩,?_⟩
  intro z w r hw hz hr
  refine ⟨?_,fun h => uniform_cap hr h hz,fun _ ht h => uniform_ratio hr ht h hz⟩
  intro h
  have hi := (finite_agreement hw ▸ hz : z ∈ W w).1
  exact (uniform_criterion z hi r hr).2.2.2.2.mp
    (contains_lower hr (Or.inl ⟨_,le_rfl,rfl⟩) (Or.inr rfl) hw h hz)

end Sumsets.MulGrid
