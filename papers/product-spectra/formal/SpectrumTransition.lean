module

public import SpectrumVisit
public import SpectrumItinerary

/-! A state stores the cost, the second score and the ratio on arrival. The first score remains a. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Duo

variable {W x y a b u v r t d g s : ℝ}

structure State where
  S : ℝ
  V : ℝ
  J : ℝ

@[expose] def Good (b : ℝ) (p : State) := p.S ∈ Icc (0:ℝ) 1 ∧ p.V ∈ Icc b 1

@[expose] def go (x y a t : ℝ) (p : State) : State :=
  ⟨move x a t p.S,max p.V (t-y)/length x a t,t⟩

@[expose] def Edge (W x y a b d : ℝ) (p q : State) :=
  q.J ∈ Icc (turn x y a b) W ∧ p.S+d*(1+q.J) ≤ 2 ∧ q = go x y a q.J p

structure Room (W x y a b d u : ℝ) : Prop where
  ok : Allowed W x y a b
  pos : 0 < d
  slack : 0 < u
  spare : d+u ≤ answer W x y a b

namespace Room
variable (h : Room W x y a b d u) {p q : State}
local notation "t₀" => turn x y a b
local notation "G₀" => visitCost W x y a b
local notation "τ₀" => inverse x a (visitCost W x y a b)
include h

theorem start : Good b ⟨cost x a W,b,W⟩ := by
  have hh := h.ok
  exact ⟨⟨(hh.ap.trans (hh.lower hh.turn_le)).le,hh.upper hh.turn_le⟩,le_rfl,
    le_of_lt (by linarith only [hh.gap,hh.small])⟩

theorem keeps (hg : Good b p) (hr : t ∈ Icc t₀ W) : Good b (go x y a t p) := by
  have hh := h.ok
  have hp := hh.len_pos hr.1
  have ht := hh.duration hr.1
  have he := hh.turn_one.trans_le hr.1
  have hl : b*length x a t ≤ t-y := by
    rw [length,← mul_div_assoc,div_le_iff₀ hh.ap]
    linarith only [hh.score_at hr.1]
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · exact div_nonneg (by linarith only [he,hg.1.1]) hp.le
  · exact (div_le_one hp).mpr (by linarith only [hg.1.2,ht])
  · exact (le_div_iff₀ hp).mpr (hl.trans (le_max_right _ _))
  exact (div_le_one hp).mpr (max_le (hg.2.2.trans (hh.long hr.1).le)
    (by linarith only [ht,hh.yp]))

theorem safe {p : State} (ht : τ₀ ≤ t) (hw : t ≤ W) (hs : p.S ≤ cost x a t+u) :
    p.S+d*(1+t) ≤ 2 := by
  have hh := h.ok
  have hl := hh.tau_ge.trans ht
  have he : d+u ≤ value x a t :=
    between (hh.turn_gt.trans_le hh.tau_ge) (hh.turn_one.trans_le hh.tau_ge)
      ht hw (add_pos h.pos h.slack).le (h.spare.trans (min_le_right _ _))
      (h.spare.trans (min_le_left _ _))
  have hp : 0 < t := zero_lt_one.trans (hh.turn_one.trans_le hl)
  rw [value,le_div_iff₀ (by positivity)] at he
  linarith only [hs,he,mul_pos h.slack hp]

theorem near {p : State} (he : t ≤ τ₀) (hs : p.S ≤ G₀+u) :
    p.S+d*(1+t) ≤ 2 := by
  have hh := h.ok
  have hv : p.S ≤ cost x a τ₀+u := by rw [hh.tau_eq];exact hs
  linarith only [h.safe le_rfl hh.tau_le hv, mul_le_mul_of_nonneg_left he h.pos.le]

theorem contract (ht : t₀ ≤ t) (hs : p.S ≤ cost x a t+u) :
    (go x y a t p).S ≤ cost x a t + a/(t₀-x)*u := by
  have hh := h.ok
  have hp := hh.len_pos ht
  have hf := h.ok.fixed ht
  rw [move,div_eq_iff hp.ne'] at hf
  have hs' : u/length x a t ≤ a/(t₀-x)*u := by
    have he : t₀-x ≤ t-x := sub_le_sub_right ht _
    rw [length,div_div_eq_mul_div,div_mul_eq_mul_div,mul_comm u]
    exact div_le_div_of_nonneg_left (mul_pos hh.ap h.slack).le hh.turn_gap he
  change move x a t p.S ≤ _
  apply le_trans _ (add_le_add_right hs' (cost x a t))
  rw [move,div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
  linarith only [hs,hf]

end Room
end Sumsets.Spectra.Duo
