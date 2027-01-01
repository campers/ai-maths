module

public import SpectrumEnvelope

/-! Pass from denominator-scale scores to the real-scale uniform exponent, including the strict cutoff. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Cut
open Sumsets.Node Sumsets.MulGrid Sumsets.Back

variable {T L U Y : ℕ → ℝ} {p : ℕ → Node} {l M x d z W D a X : ℝ} {q : ℚ}

/-- There is a qualifying rational at each designated start. -/
@[expose] def Hits (z : ℝ) (Y T : ℕ → ℝ) : Prop :=
  ∀ i, ∃ q : ℚ, (q.den:ℝ) = Y i ∧ |z-(q:ℝ)| ≤ 1/Y i^(T i+1)

/-- A retained start before the cutoff dominates each sufficiently good candidate.
The competing denominator is strictly less than the next start. -/
@[expose] def Caps (z x : ℝ) (Y T : ℕ → ℝ) : Prop :=
  ∃ B : ℝ, ∀ n, ∀ q : ℚ, B ≤ q.den → (q.den:ℝ) < Y n → Strong z q →
    ∃ i < n, 1/(1000000000*Y i^(T i-x)*(q.den:ℝ)^(1+x)) ≤ |z-(q:ℝ)|

theorem Branch.hits (h : Branch z T L D p) : Hits z (fun i => (p i).Q) T := by
  intro i
  obtain ⟨q,hq,hq'⟩ := primitive_den (p i)
  exact ⟨q,hq',by rw [hq]; exact (h.precision i).2⟩

theorem Branch.caps (h : Branch z T L D p) (x : ℝ) : Caps z x (fun i => (p i).Q) T := by
  refine ⟨(p 0).Q,?_⟩
  intro n q hq hn hs
  obtain ⟨i,hi,he⟩ := h.identify hq hs
  rw [he] at hn
  refine ⟨i,h.mono.lt_iff_lt.mp hn,?_⟩
  dsimp only
  rw [he,hi,mul_assoc,← Real.rpow_add (p i).positive,show T i-x+(1+x) = T i+1 by ring]
  exact (h.precision i).1

theorem strong_link (hx : 1 ≤ x) (hz : Irrational z) (hd : 0 < d) (B : ℝ) :
    ∀ᶠ X in atTop, ∀ q : ℚ, Link z (1+x) d X q → B ≤ q.den ∧ Strong z q := by
  obtain ⟨K,hK⟩ := (power_strong (show 2 < d+(1+x) by linarith)).exists
  filter_upwards [large (by linarith : 0 ≤ 1+x) hd hz (max K B)] with X h q hq
  have hb := (h q hq).le
  have hp := Back.pos q
  refine ⟨(le_max_right _ _).trans hb,hK q ((le_max_left _ _).trans hb) z ?_⟩
  rw [Real.rpow_add hp]
  exact hq.2.trans (one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hp.le hq.1.le hd.le) (by positivity)))

namespace Starts
variable (h : Starts Y L D) (r : RangeBounds T L l M) (hx : 1 ≤ x)
  (hu : Scores T L U x)
include h r hx hu

theorem links (hh : Hits z Y T)
    (hd : 0 < d) (ha : d < a) (he : ∀ᶠ n in atTop, a ≤ U n) :
    Linked z (1+x) d := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp (h.visit r hx hu hd ha he)
  filter_upwards [eventually_gt_atTop (Y k)] with X hX
  obtain ⟨n,hn,hn'⟩ := h.before ((h.mono.monotone (Nat.zero_le k)).trans_lt hX)
  obtain ⟨i,hi,hb⟩ := hk (n+1) (h.mono.le_iff_le.mp (hX.le.trans hn'))
  obtain ⟨q,hq,hq'⟩ := hh i
  have hp := h.pos i
  have hp' := (h.pos k).trans hX
  refine ⟨q,hq.trans_lt ((h.mono.monotone (show i ≤ n from Nat.lt_succ_iff.mp hi)).trans_lt hn),
    hq'.trans (one_div_le_one_div_of_le ?_ ?_)⟩
  · rw [hq]
    positivity
  rw [hq]
  apply le_trans (mul_le_mul_of_nonneg_right
    ((Real.rpow_le_rpow hp'.le hn' hd.le).trans hb) (by positivity))
  rw [← Real.rpow_add hp,show T i-x+(1+x) = T i+1 by ring]

theorem lower_tests (hz : Irrational z) (hc : Caps z x Y T)
    (hd : 0 < d) (hd' : a < d) (hs : Linked z (1+x) d) :
    ∀ᶠ n in atTop, a ≤ U n := by
  obtain ⟨B,hB⟩ := hc
  filter_upwards [h.diverges.eventually hs,h.diverges.eventually (strong_link hx hz hd B),
    ((tendsto_rpow_atTop (sub_pos.mpr hd')).comp h.diverges).eventually
      (eventually_gt_atTop 1000000000)] with n hn h₁ h₂
  obtain ⟨q,hq⟩ := hn
  obtain ⟨hb,hs'⟩ := h₁ q hq
  obtain ⟨i,hi,he⟩ := hB n q hb hq.1 hs'
  by_contra! hlt
  have hY := h.pos n
  have hY' := h.pos i
  have hp := Back.pos q
  change 1000000000 < Y n^(d-a) at h₂
  rw [Real.rpow_sub hY,lt_div_iff₀ (by positivity)] at h₂
  have h₃ := (mul_le_mul_of_nonneg_left
    ((h.dominates r hx hu n i hi).trans (Real.rpow_le_rpow_of_exponent_le (h.one n) hlt.le))
      (by norm_num : (0:ℝ) ≤ 1000000000)).trans_lt h₂
  exact he.not_gt (hq.2.trans_lt (one_div_lt_one_div_of_lt (by positivity)
    (mul_lt_mul_of_pos_right h₃ (by positivity))))

theorem uniform (hz : Irrational z) (hh : Hits z Y T) (hc : Caps z x Y T)
    (ha : Low U a) : f z x = a := by
  obtain ⟨hw,hn,_⟩ := uniform_lub hz (by linarith : 2 ≤ 1+x)
  have ha' : 0 ≤ a := by
    by_contra! hl
    obtain ⟨i,hi⟩ := (ha.2 0 hl).exists
    exact hi.not_ge (hu.bounds r hx i).1
  apply le_antisymm
  · apply hw.2
    rintro d (rfl|⟨hd,hd'⟩)
    · exact ha'
    by_contra! hlt
    obtain ⟨b,hb,he⟩ := exists_between hlt
    obtain ⟨_,hi,hb'⟩ := ((ha.2 b hb).and_eventually (h.lower_tests r hx hu hz hc hd he hd')).exists
    exact hi.not_ge hb'
  by_contra! hlt
  obtain ⟨b,hb,he⟩ := exists_between hlt
  obtain ⟨c,hc',hc''⟩ := exists_between he
  have hp : 0 < b := hn.trans_lt hb
  exact hb.not_ge (hw.1 (Or.inr ⟨hp,h.links r hx hu hh hp hc' (ha.1 _ hc'')⟩))

end Starts
end Sumsets.Spectra.Cut
