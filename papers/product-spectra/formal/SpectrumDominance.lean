module

public import SpectrumClip

/-! A strict improvement at the smallest argument dominates all skipped candidates at every larger argument. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Record
open Sumsets.Back Sumsets.MulGrid Sumsets.Spectra.Cut Sumsets.Spectra.History

variable {z x y a b d l X A W : ℝ} {p : ℕ → ℚ} {q r : ℚ} {Y T L S U : ℕ → ℝ}

theorem scale_loss (z x y : ℝ) (q : ℚ) :
    loss z y q = loss z x q * Q q^(y-x) := by
  unfold loss
  rw [mul_assoc,← Real.rpow_add (pos _),show 1+x+(y-x) = 1+y by ring]

namespace Run
variable (h : Run z x p)
include h

theorem index (hq : Q (p 0) ≤ Q q) :
    ∃ i, Q (p i) ≤ Q q ∧ Q q < Q (p (i+1)) := by
  classical
  have he : ∃ n, Q q < Q (p n) := (h.diverges.eventually (eventually_gt_atTop _)).exists
  have hh := Nat.find_spec he
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find he ≠ 0 by
    intro h₁;rw [h₁] at hh;exact hq.not_gt hh)
  exact ⟨k,le_of_not_gt (Nat.find_min he (by omega)),by rw [hk] at hh;exact hh⟩

theorem dominates (hy : x ≤ y) {i : ℕ} (hi : Q (p i) ≤ Q q)
    (hq : Q q < Q (p (i+1))) :
    1/(2*Q (p i)^(ratio z p i-y)) ≤ loss z y q := by
  apply (h.current i y).trans
  rw [scale_loss z x y (p i),scale_loss z x y q]
  exact mul_le_mul (h.min i q hq) (Real.rpow_le_rpow (pos _).le hi (sub_nonneg.mpr hy))
    (Real.rpow_nonneg (pos _).le _) (loss_pos h.irr _ _).le

theorem caps (hy : x ≤ y) : Caps z y (fun i => Q (p i)) (ratio z p) := by
  refine ⟨Q (p 0),?_⟩
  intro n q hq hn _
  obtain ⟨i,hi,hq'⟩ := h.index hq
  refine ⟨i,h.mono.lt_iff_lt.mp (hi.trans_lt hn),?_⟩
  have hh := h.dominates hy hi hq'
  unfold loss at hh
  have h₁ : 0 < Q (p i) := pos _
  have h₂ : 0 < Q q := pos _
  rw [← div_le_iff₀ (by positivity),div_div] at hh
  exact le_trans (one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by norm_num : (2:ℝ) ≤ 1000000000) (by positivity)) (by positivity))) hh

theorem hits : Hits z (fun i => Q (p i)) (ratio z p) :=
  fun i => ⟨p i,rfl,(h.value i).2⟩

theorem high_upper (ho : z ∈ Exact (1+W)) (b : ℝ) (hb : W < b) :
    ∀ᶠ i in atTop, ratio z p i ≤ b := by
  by_contra! hf
  have he : 1+b ∈ RationalOrders z := by
    intro hfin
    obtain ⟨M,hM⟩ := (Set.Finite.image (fun q : ℚ => (q.den:ℝ)) hfin).bddAbove
    obtain ⟨i,hi,ht⟩ := (hf.and_eventually (h.diverges.eventually (eventually_gt_atTop M))).exists
    have hp : 0 < Q (p i) := pos _
    have hh : |z-(p i:ℝ)| ≤ 1/Q (p i)^(1+b) := (h.value i).2.trans
      (one_div_le_one_div_of_le (by positivity)
        (Real.rpow_le_rpow_of_exponent_le (den _) (by linarith only [hi])))
    exact ht.not_ge (hM ⟨_,hh,rfl⟩)
  linarith only [hb,ho.1 he]

theorem high_lower (ho : z ∈ Exact (1+W)) (hx : x < W) (b : ℝ) (hb : b < W) :
    ∃ᶠ i in atTop, b < ratio z p i := by
  obtain ⟨v,hv,hv'⟩ := exists_between (show 1+max b x < 1+W from
    add_lt_add_right (max_lt hb hx) _)
  obtain ⟨w,hw,hw',_⟩ := (show IsLUB (RationalOrders z) (1+W) from ho).exists_between hv'
  have hw₁ : 0 < w := by linarith only [h.arg,hv,hw',le_max_right b x]
  have hw₂ : 0 < w-(1+b) := by linarith only [hv,hw',le_max_left b x]
  apply frequently_atTop.mpr
  intro k
  obtain ⟨m,hm,he⟩ := ((eventually_ge_atTop k).and
    (((tendsto_rpow_atTop hw₂).comp h.diverges).eventually (eventually_gt_atTop 2))).exists
  obtain ⟨q,hq,hq'⟩ := far_order (B:=Q (p m)) hw₁.le hw
  obtain ⟨i,hi,hq''⟩ := h.index ((h.mono.monotone (Nat.zero_le m)).trans hq.le)
  have hmi : m ≤ i := le_of_not_gt fun hlt =>
    hq.not_ge (hq''.le.trans (h.mono.monotone (show i+1 ≤ m from hlt)))
  refine ⟨i,hm.trans hmi,?_⟩
  have hq₀ : 0 < Q q := pos _
  have hp : 0 < Q (p i) := pos _
  have hu : loss z x q ≤ 1/Q (p i)^(w-(1+x)) := by
    unfold loss
    apply le_trans (mul_le_mul_of_nonneg_right hq' (by positivity))
    apply le_trans _ (one_div_le_one_div_of_le (by positivity)
      (Real.rpow_le_rpow hp.le hi (by linarith only [hw',hv,le_max_right b x])))
    change 1/Q q^w * Q q^(1+x) ≤ 1/Q q^(w-(1+x))
    rw [Real.rpow_sub hq₀]
    exact le_of_eq (by field_simp)
  have ha : 2 < Q (p i)^(w-(1+b)) :=
    (show 2 < Q (p m)^(w-(1+b)) from he).trans_le
      (Real.rpow_le_rpow (pos _).le (h.mono.monotone hmi) hw₂.le)
  by_contra! hlt
  have hsm : 2*Q (p i)^(ratio z p i-x) < Q (p i)^(w-(1+x)) := by
    apply lt_of_lt_of_le (mul_lt_mul_of_pos_right ha (by positivity))
    rw [← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_le (h.base i).le (by linarith)
  exact ((h.follows hq'').trans hu).not_gt (one_div_lt_one_div_of_lt (by positivity) hsm)

theorem high (ho : z ∈ Exact (1+W)) (hx : x < W) : High (ratio z p) W :=
  ⟨h.high_upper ho,h.high_lower ho hx⟩

end Run
end Sumsets.Spectra.Record
