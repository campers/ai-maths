module

public import SpectrumAllReal
public import SpectrumShapeQuestion

/-! A comparison of two candidate itineraries. The larger partner has a strictly higher terminal cost if its dimension has failed to increase. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {d e θ φ c b N : ℝ} {n j : ℕ}


theorem drive_cross (H : Drive second d c θ n) (hc : c ∈ rangeC) : Cross c d θ n :=
  ⟨hc,⟨H.lo.le,H.hi.le⟩,Ioc_subset_Icc_self H.fraction,H.index,sub_eq_zero.mpr H.bill.symm⟩

theorem Cross.cost_strict (H : Cross c d θ n) (G : Cross b e φ j) (hc : c < b)
    (h : d ≤ e) : second.S e φ j < second.S d θ n := by
  by_contra! hs
  have ht := H.speed G hc.le h
  have ht' : second.T e φ j ≤ second.T d θ n := by
    apply le_of_mul_le_mul_left _ (dp H.rate)
    linarith only [charge H.rate θ H.index, charge G.rate φ G.index,hs,
      mul_le_mul_of_nonneg_right h (show 0 ≤ 1+second.T e φ j by linarith only [G.beyond])]
  have he := le_antisymm ht ht'
  have hs' : second.S e φ j ≤ second.S d θ n := by
    have hb := charge H.rate θ H.index
    rw [he] at hb
    linarith only [hb,charge G.rate φ G.index,
      mul_le_mul_of_nonneg_right h (show 0 ≤ 1+second.T e φ j by linarith only [G.beyond])]
  have hr : second.endRatio d θ n ≤ second.endRatio e φ j := by
    rw [endRatio,endRatio,he]
    exact add_le_add_right (div_le_div_of_nonneg_left
      (by linarith only [G.beyond]) (sp G.rate G.first _) hs') _
  have hu := mul_lt_mul_of_pos_right hc (rp H.rate H.first n)
  linarith only [hu,mul_le_mul_of_nonneg_left hr G.parameter.1.le,H.bill,G.bill,he]

theorem retreat {k m : ℕ} (H : Drive second d c θ n) (G : Drive second e b φ j)
    (h : d ≤ e) (h₀ : 0 < k ∨ θ = 1)
    (hs : second.S e φ (m+1) < second.S d θ (k+1)) :
    second.S e φ m < second.S d θ k := by
  by_contra! hb
  have ht : second.T e φ m ≤ second.T d θ k := by
    apply le_of_mul_le_mul_left _ H.dp
    linarith only [G.charge_le m,H.saturated h₀,hb,
      mul_le_mul_of_nonneg_right h (show 0 ≤ 1+second.T e φ m by linarith only [G.tp m])]
  have he : e ∈ domain := ⟨G.lo.le,G.hi.le⟩
  exact hs.not_ge (cost_mono he (Ioc_subset_Icc_self G.fraction) hb ht)

@[expose] def weighted (d θ : ℝ) (k : ℕ) := second.Q d θ k*(second.S d θ k+2)

theorem spent (H : Drive second d c θ n) (k : ℕ) :
    second.Q d θ (k+1)*(second.S d θ (k+1)-second.a) = weighted d θ k := by
  rw [Q,mul_assoc,mul_comm (second.len _),H.save,weighted]
  change _ * (_+3-1) = _
  ring

theorem root_bound (H : Drive second d c θ n) (k : ℕ) : second.σ+2 ≤ weighted d θ k := by
  induction k with
  | zero => simp [weighted,Q,S]
  | succ k ih =>
    refine ih.trans ?_
    rw [← spent H k,weighted]
    exact mul_le_mul_of_nonneg_left
      (by linarith only [H.ap]) (H.pp _).le

theorem inflate (G : Drive second e b φ j) {m : ℕ} {r q : ℝ}
    (hr : second.a < r) (hu : second.S e φ (m+1) < r) (hb : q*(r-second.a) ≤ weighted e φ m) :
    q < second.Q e φ (m+1) ∧ q*(r+2) < weighted e φ (m+1) := by
  rw [← spent G m] at hb
  have hq := lt_of_mul_lt_mul_right
    (hb.trans_lt (mul_lt_mul_of_pos_left (sub_lt_sub_right hu second.a) (G.pp _)))
    (sub_nonneg.mpr hr.le)
  refine ⟨hq,?_⟩
  unfold weighted
  linarith only [hb,mul_lt_mul_of_pos_right hq (show 0 < second.a+2 by linarith only [G.ap])]

end Sumsets.Spectra.IntegerFamily
