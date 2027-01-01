module

public import SpectrumCrossContinuous

/-! Compare two crossings by clearing the denominators at the final step. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {d e θ φ c b N : ℝ} {n j : ℕ}


theorem speed_lt (hd : d ∈ domain) (h : d < e) {s t : ℝ}
    (hs : s ≤ t) (ht : t < 1) :
    (2-t)/e-1 < (2-s)/d-1 := by
  apply sub_lt_sub_right
  exact (div_lt_div_of_pos_left (by linarith only [ht]) (dp hd) h).trans_le
    (div_le_div_of_nonneg_right (sub_le_sub_left hs _) (dp hd).le)

theorem cost_mono (he : e ∈ domain) (hb : φ ∈ unit)
    (hs : second.S d θ n ≤ second.S e φ j) (ht : second.T e φ j ≤ second.T d θ n) :
    second.S d θ (n+1) ≤ second.S e φ (j+1) := by
  rw [cost_step,cost_step]
  apply add_le_add_right
  exact div_le_div₀ (by linarith only [sp he hb j]) (by linarith only [hs])
    (by linarith only [tl he hb j]) (by linarith only [ht])

theorem compared (hd : d ∈ domain) (he : e ∈ domain) (ha : θ ∈ unit) (hb : φ ∈ unit)
    (h : d < e) (hh : φ ≤ θ) (n : ℕ) :
    second.S d θ n ≤ second.S e φ n ∧ second.T e φ n ≤ second.T d θ n := by
  induction n with
  | zero =>
    refine ⟨le_rfl,?_⟩
    rw [T_start,T_start,headRatio,headRatio]
    have hs : second.t e 0 < second.t d 0 :=
      speed_lt hd h (le_refl second.σ) (by norm_num [second,Family.s])
    have ht : second.u ≤ second.t e 0 := high he le_rfl
    exact add_le_add_right (mul_le_mul hh (sub_le_sub_right hs.le _) (sub_nonneg.mpr ht) ha.1) _
  | succ k ih =>
    have hs := cost_mono he hb ih.1 ih.2
    rw [T_pos_index (Nat.succ_pos k),T_pos_index (Nat.succ_pos k)]
    exact ⟨hs,(speed_lt hd h hs (su he hb _)).le⟩

theorem strict_speed (hd : d ∈ domain) (he : e ∈ domain) (ha : θ ∈ unit) (hb : φ ∈ unit)
    (h : d < e) (hh : φ ≤ θ) (hn : 1 ≤ n) : second.T e φ n < second.T d θ n := by
  rw [T_pos_index hn,T_pos_index hn]
  exact speed_lt hd h (compared hd he ha hb h hh n).1 (su he hb n)

theorem Cross.product (H : Cross c d θ n) :
    (second.T d θ n-5)*second.S d θ n =
      c*(second.S d θ n+second.T d θ n-1) := by
  rw [H.bill,mul_assoc,endRatio,add_mul,one_mul,div_mul_cancel₀ _ (sp H.rate H.first n).ne']
  ring

theorem Cross.speed (H : Cross c d θ n) (G : Cross b e φ j)
    (hc : c ≤ b) (h : d ≤ e) : second.T d θ n ≤ second.T e φ j := by
  by_contra! ht
  have hs : second.S e φ j-second.S d θ n ≤ second.T d θ n-second.T e φ j := by
    linarith only [charge H.rate θ H.index,charge G.rate φ G.index,
      mul_le_mul_of_nonneg_right h (show 0 ≤ 1+second.T e φ j by linarith only [G.beyond]),
      mul_le_mul_of_nonneg_right (du H.rate).le (sub_nonneg.mpr ht.le)]
  have hh : c < second.T e φ j-5 := by
    rw [G.bill]
    exact hc.trans_lt (lt_mul_of_one_lt_right G.parameter.1
      ((show 1 < second.T e φ j by linarith only [G.beyond]).trans
        (ratio_gt G.rate G.first j)))
  have hp : second.T e φ j-5 < second.S d θ n :=
    lt_trans (by linarith only [G.near] : second.T e φ j-5 < 1/4) (strip H.rate H.first n).1
  have ht' : 0 ≤ second.S e φ j+second.T e φ j-1 := by
    linarith only [sp G.rate G.first j,G.beyond]
  linarith only [H.product,G.product,mul_le_mul_of_nonneg_right hc ht',
    mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hh.le),
    mul_lt_mul_of_pos_right hp (sub_pos.mpr ht)]

theorem Cross.order (H : Cross c d θ n) (G : Cross b e φ n)
    (hc : c ≤ b) (h : φ ≤ θ) : e ≤ d := by
  by_contra! hl
  exact (H.speed G hc hl.le).not_gt (strict_speed H.rate G.rate H.first G.first hl h H.index)

theorem Cross.unique (H : Cross c d θ n) (G : Cross c e θ n) : d = e :=
  le_antisymm (G.order H le_rfl le_rfl) (H.order G le_rfl le_rfl)

end Sumsets.Spectra.IntegerFamily
