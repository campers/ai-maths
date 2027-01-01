module

public import BackwardCosts

/-! Telescoping gives (20). A higher trial dimension decreases every inverse cost after the zeroth. -/

public section
noncomputable section
open Set
namespace Sumsets.Spectra.IntegerFamily.Inverse
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {d e θ φ c N : ℝ} {n i : ℕ}

theorem step_cancel (hd : d ∈ domain) (hθ : θ ∈ unit) (k : ℕ) :
    second.len (second.T d θ k)*(second.S d θ (k+1)-1/4) = second.S d θ k+2 := by
  have hp := (lp hd hθ k).ne'
  rw [cost_step,add_sub_cancel_left,← len_eq,mul_div_cancel₀ _ hp]

theorem cancel (hd : d ∈ domain) (hθ : θ ∈ unit) (n : ℕ) :
    second.Q d θ (n+1) = value n (second.S d θ) := by
  have aux (m : ℕ) : second.Q d θ (m+1)*(second.S d θ (m+1)-1/4) =
      (587/638+2)*(∏ j ∈ Finset.range m,
        (second.S d θ (j+1)+2)/(second.S d θ (j+1)-1/4)) := by
    induction m with
    | zero =>
      rw [Q,Q,one_mul,step_cancel hd hθ,Finset.prod_range_zero,mul_one]
      norm_num [S,second]
    | succ m ih =>
      rw [Q,mul_assoc,step_cancel hd hθ,Finset.prod_range_succ,← mul_assoc,← ih,
        mul_assoc,mul_div_cancel₀ _ (sub_pos.mpr (strip hd hθ (m+1)).1).ne']
  rw [value,div_mul_eq_mul_div,eq_div_iff (sub_pos.mpr (strip hd hθ (n+1)).1).ne']
  exact aux n

theorem price (H : Cross c d θ (n+1)) : B n c d = second.Q d θ (n+1) :=
  ((costs_cross H).value_eq H.rate).trans (cancel H.rate H.first n).symm

theorem inverse_lt (H : Cross c d θ (n+1)) (G : Cross c e φ (n+1)) (h : d < e)
    (hi : 1 ≤ i) (hi' : i ≤ n+1) : second.S e φ i < second.S d θ i := by
  have hk : second.S e φ (n+1) < second.S d θ (n+1) := by
    have ht := H.speed G le_rfl h.le
    have hm := mul_lt_mul_of_pos_right h (show 0 < 1+second.T d θ (n+1) by
      linarith only [H.beyond])
    linarith only [charge H.rate θ H.index,charge G.rate φ G.index,hm,
      mul_le_mul_of_nonneg_left ht (dp G.rate).le]
  by_contra! hl
  exact hk.not_ge (propagate (costs_cross H) (costs_cross G) H.rate G.rate h.le hi hi' hl).1

theorem price_lt (H : Cross c d θ (n+1)) (G : Cross c e φ (n+1)) (h : d < e) :
    B n c d < B n c e := by
  rw [(costs_cross H).value_eq H.rate,(costs_cross G).value_eq G.rate,value,value]
  have hf (k : ℕ) : 0 < (second.S d θ k+2)/(second.S d θ k-1/4) :=
    div_pos (by linarith only [sp H.rate H.first k]) (sub_pos.mpr (strip H.rate H.first _).1)
  have h0 := (strip G.rate G.first (n+1)).1
  have h1 := inverse_lt H G h (by omega : 1 ≤ n+1) le_rfl
  refine lt_of_lt_of_le (mul_lt_mul_of_pos_right
    (div_lt_div_of_pos_left (by norm_num : (0:ℝ) < 587/638+2)
      (sub_pos.mpr h0) (sub_lt_sub_right h1 (1/4)))
    (Finset.prod_pos fun j _ => hf (j+1))) ?_
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun j _ => (hf (j+1)).le) ?_)
    (div_nonneg (by norm_num) (sub_nonneg.mpr h0.le))
  intro j hj
  have hjn := Finset.mem_range.mp hj
  have hs := inverse_lt H G h (by omega : 1 ≤ j+1) (by omega)
  rw [div_le_div_iff₀ (sub_pos.mpr (strip H.rate H.first _).1)
    (sub_pos.mpr (strip G.rate G.first _).1)]
  linarith only [hs]

theorem strictly_between (hc : c ∈ rangeC) (hn : 1 ≤ n) : δ n c < δ (n+1) c := by
  rw [endpoint hc hn,endpoint hc (by omega),← delta_zero hc hn]
  have H := cross hc zero_param (n:=n+1) (by omega) (Or.inl (by omega))
  have G := standard hc (n:=n+1) (by omega)
  refine (G.order H le_rfl zero_le_one).lt_of_ne ?_
  intro he
  rw [he] at H
  have h1 := (costs_cross H).same (costs_cross G).equations G.rate 1 (by omega)
  rw [cost_step,cost_step,at_zero,full_ratio,S] at h1
  have hx : second.u < (2-second.σ)/delta (n+1) 1 c - 1 := by
    have hw : (2-second.σ)/second.D-1 = second.u := by norm_num [second,Family.D]
    rw [← hw]
    exact sub_lt_sub_right (div_lt_div_of_pos_left (by norm_num [second]) (dp G.rate) G.hi) _
  have hp : 0 < 4*(second.u-3) := by norm_num [second]
  exact (div_lt_div_of_pos_left (by norm_num [second] : 0 < second.σ+2) hp
    (mul_lt_mul_of_pos_left (sub_lt_sub_right hx 3) (by norm_num))).ne
      (add_left_cancel h1).symm

end Sumsets.Spectra.IntegerFamily.Inverse
