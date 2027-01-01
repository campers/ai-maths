module

public import ProductOrdered
public import ProductRows

/-! The two-point restrictions alone do not characterize three values. -/

public section
noncomputable section
open Set Filter
open scoped Topology
namespace Sumsets.MulGrid
open Sumsets.Sieve Sumsets.Node

open Sumsets.Back
open scoped Pointwise

variable {c e p : Node} {g l a x z r s d w : ℝ} {q : ℚ} {p : ℚ} {b t u v T X : ℝ}


theorem usable (hz : Irrational z) (hr : 2 ≤ r) (hd : 0 ≤ d) (hu : d < uniformOrder z r) :
    ∃ a, d < a ∧ Linked z r a := by
  obtain ⟨a,ha,ha',_⟩ := (uniform_lub hz hr).1.exists_between hu
  rcases ha with rfl | ⟨_,h⟩
  · exact (hd.not_gt ha').elim
  exact ⟨a,ha',h⟩

theorem chord_lift (hz : Irrational z) (hr : 2 ≤ r) (hs : r < s) (ht : s < t)
    (hc : uniformOrder z s*(t-r) < uniformOrder z r*(t-s)+uniformOrder z t*(s-r))
    (hu : 0 < u) (hv : 0 < v)
    (h : ∀ a b : ℝ, 0 < a → 0 < b → Linked z r a → Linked z t b →
      uniformOrder z s*(t-r) < a*(t-s)+b*(s-r) → b*u ≤ (1-a)*v) :
    uniformOrder z t*u ≤ (1-uniformOrder z r)*v := by
  by_contra! hh
  obtain ⟨_,ha,ha'⟩ := uniform_lub hz hr
  have hb : 0 < uniformOrder z t := pos_of_mul_pos_left
    ((mul_nonneg (sub_nonneg.mpr ha') hv.le).trans_lt hh) hu.le
  have hr' := hb.trans_le (uniform_fall hr (hs.trans ht).le hz)
  let D := uniformOrder z s*(t-r)
  have hm : max 0 (max ((D-uniformOrder z r*(t-s))/(s-r))
      ((1-uniformOrder z r)*v/u)) < uniformOrder z t := by
    rw [max_lt_iff,max_lt_iff,div_lt_iff₀ (sub_pos.mpr hs),div_lt_iff₀ hu]
    exact ⟨hb,by unfold D;linarith only [hc],hh⟩
  obtain ⟨b,hb',hb''⟩ := usable hz (by linarith : 2 ≤ t) (le_max_left _ _) hm
  rw [max_lt_iff,max_lt_iff,div_lt_iff₀ (sub_pos.mpr hs),div_lt_iff₀ hu] at hb'
  have hn : max 0 (max ((D-b*(s-r))/(t-s)) (1-b*u/v)) < uniformOrder z r := by
    rw [max_lt_iff,max_lt_iff,sub_lt_comm,lt_div_iff₀ hv,
        div_lt_iff₀ (sub_pos.mpr ht)]
    exact ⟨hr',by linarith only [hb'.2.1],hb'.2.2⟩
  obtain ⟨a,ht',ha''⟩ := usable hz hr (le_max_left _ _) hn
  rw [max_lt_iff,max_lt_iff,sub_lt_comm,lt_div_iff₀ hv,div_lt_iff₀ (sub_pos.mpr ht)] at ht'
  exact ht'.2.2.not_ge (h a b ht'.1 hb'.1 ha'' hb'' (by
    change D < _;linarith only [ht'.2.1]))

theorem chord_link (hz : Irrational z) (hr : 2 ≤ r) (hs : r < s) (ht : s < t)
    (ha : 0 < a) (hb : 0 < b) (h₁ : Linked z r a) (h₂ : Linked z t b)
    (hc : uniformOrder z s*(t-r) < a*(t-s)+b*(s-r))
    (hf : ∀ᶠ X : ℝ in atTop, ∀ q, Link z t b X q → X^v ≤ (q.den:ℝ)) :
    (b+v*(t-1))*(r-1) ≤ 1-a := by
  by_contra! hh
  have hp := sub_pos.mpr (hs.trans ht)
  have he := (lt_div_iff₀ hp).mpr hc
  obtain ⟨hu,hn,_⟩ := uniform_lub hz (hr.trans hs.le)
  have hd := hn.trans_lt he
  exact he.not_ge (hu.1 (Or.inr ⟨hd,
    ordered_links hz hr hs ht ha hb h₁ h₂ hf hh hd (div_mul_cancel₀ _ hp.ne')⟩))

theorem chord_restriction : ChordRestriction := by
  intro z r s t hz hr hs ht hc
  have hp : 0 < r-1 := by linarith
  constructor
  · rw [← mul_one (1-uniformOrder z r)]
    apply chord_lift hz hr hs ht hc hp zero_lt_one
    intro a b ha hb h₁ h₂ h₃
    have hh := chord_link (v:=0) hz hr hs ht ha hb h₁ h₂ h₃
      (Eventually.of_forall (fun X q _ => by rw [Real.rpow_zero];exact Back.den q))
    simpa only [zero_mul,add_zero,mul_one] using hh
  intro w hw he
  rw [mul_assoc]
  apply chord_lift hz hr hs ht hc (mul_pos (by linarith) hp) (sub_pos.mpr hw)
  intro a b ha hb h₁ h₂ h₃
  have hlim : Tendsto (fun V : ℝ => b*((V-1)*(r-1)) - (1-a)*(V-t)) (𝓝[>] w)
      (𝓝 (b*((w-1)*(r-1)) - (1-a)*(w-t))) :=
    (continuousWithinAt_const.mul ((continuousWithinAt_id.sub
      continuousWithinAt_const).mul continuousWithinAt_const)).sub
      (continuousWithinAt_const.mul (continuousWithinAt_id.sub continuousWithinAt_const))
  apply sub_nonpos.mp
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with V hv
  have hw' := hw.trans (show w < V from hv)
  have hv' : 0 < V-t := sub_pos.mpr hw'
  have hh := chord_link hz hr hs ht ha hb h₁ h₂ h₃
    (scale_floor (by linarith : 0 ≤ t) hb hz hw'
      (fun ho => (show w < V from hv).not_ge ((show IsLUB _ w from he).1 ho)))
  field_simp at hh
  linarith only [hh]

theorem pair_only : PairOnly := by
  refine ⟨(finite_rows le_rfl (by norm_num) (by norm_num)).mpr (by norm_num),
    (finite_rows le_rfl (by norm_num) (by norm_num)).mpr (by norm_num),
    (finite_rows (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num),?_⟩
  rintro ⟨z,hz,h₁,h₂,h₃⟩
  have hi := (finite_agreement (show (2:ℝ) ≤ 7 by norm_num) ▸ hz : z ∈ W 7).1
  have h := (chord_restriction z 2 3 4 hi le_rfl (by norm_num) (by norm_num)
    (by rw [h₁,h₂,h₃];norm_num)).1
  rw [h₁,h₃] at h
  norm_num at h

end Sumsets.MulGrid
