module

public import SpectrumRectangle

/-! A ratio at least five takes the next step strictly beyond the terminal interval. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {d e θ φ c b N : ℝ} {n j : ℕ}


theorem sp (h : d ∈ domain) (he : θ ∈ unit) (n : ℕ) : 0 < second.S d θ n :=
  lt_trans (by norm_num) (strip h he n).1

theorem su (h : d ∈ domain) (he : θ ∈ unit) (n : ℕ) : second.S d θ n < 1 :=
  (strip h he n).2.1.trans_lt (by norm_num [second])

theorem tl (h : d ∈ domain) (he : θ ∈ unit) (n : ℕ) : 4 < second.T d θ n :=
  lt_of_lt_of_le (by norm_num [second]) (strip h he n).2.2

theorem lp (h : d ∈ domain) (he : θ ∈ unit) (n : ℕ) : 0 < second.len (second.T d θ n) :=
  ell_pos.trans_le (len_mono.monotone (strip h he n).2.2)

theorem time_lower (h : d ∈ domain) (he : θ ∈ unit) (n : ℕ) : second.ell^n ≤ second.Q d θ n := by
  induction n with
  | zero => simp [Q]
  | succ k ih =>
    rw [Q,pow_succ]
    have hp := ell_pos
    exact mul_le_mul ih (len_mono.monotone (strip h he k).2.2) hp.le ((pow_pos hp k).le.trans ih)

theorem qp (h : d ∈ domain) (he : θ ∈ unit) (n : ℕ) : 0 < second.Q d θ n :=
  (pow_pos ell_pos n).trans_le (time_lower h he n)

theorem ratio_le (h : d ∈ domain) (he : θ ∈ unit) (n : ℕ) :
    second.endRatio d θ n ≤ 4*second.T d θ n-3 := by
  rw [endRatio,← le_sub_iff_add_le',div_le_iff₀ (sp h he n)]
  linarith only [mul_le_mul_of_nonneg_left (strip h he n).1.le
    (show 0 ≤ second.T d θ n-1 by linarith only [tl h he n])]

theorem ratio_gt (h : d ∈ domain) (he : θ ∈ unit) (n : ℕ) :
    second.T d θ n < second.endRatio d θ n := by
  rw [endRatio,← sub_lt_iff_lt_add',lt_div_iff₀ (sp h he n)]
  exact mul_lt_of_lt_one_right (by linarith only [tl h he n]) (su h he n)

theorem rp (h : d ∈ domain) (he : θ ∈ unit) (n : ℕ) : 0 < second.endRatio d θ n :=
  lt_trans (by norm_num) ((tl h he n).trans (ratio_gt h he n))

theorem charge (h : d ∈ domain) (θ : ℝ) (hn : 1 ≤ n) :
    second.S d θ n + d*(1+second.T d θ n) = 2 := by
  rw [T_pos_index hn,add_sub_cancel,mul_div_cancel₀ _ (dp h).ne']
  ring

theorem cost_step (d θ : ℝ) (n : ℕ) :
    second.S d θ (n+1) = 1/4 + (second.S d θ n+2)/(4*(second.T d θ n-3)) := by
  rw [S_step,len_eq]
  change 1/4+(second.S d θ n+3-1)/_ = _
  rw [show second.S d θ n+3-1 = second.S d θ n+2 by ring]

theorem jump_over (h : d ∈ domain) (he : θ ∈ unit) (ht : 5 ≤ second.T d θ n) :
    201/40 < second.T d θ (n+1) := by
  have hs := su h he n
  have h₁ : second.S d θ (n+1) < 5/8 := by
    rw [cost_step,← lt_sub_iff_add_lt',div_lt_iff₀ (by linarith only [ht])]
    linarith only [hs,ht]
  rw [T_pos_index (Nat.succ_pos n),lt_sub_iff_add_lt,lt_div_iff₀ (dp h)]
  linarith only [du' h,h₁]

end Sumsets.Spectra.IntegerFamily
