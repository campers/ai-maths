module

public import ProfitBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section
namespace MaxOrder.Packing
open Finset Real

theorem box_power {B : ℝ} (hb : 16 ≤ B) : box B + 1 ≤ B^4 := by
  have hh : 256 ≤ B^2 := by nlinarith
  have he := mul_le_mul_of_nonneg_right hh (sq_nonneg B)
  unfold box
  nlinarith

theorem selected_gain {B : ℝ} {i : Bool} {u : Lot} (hb : 16 ≤ B)
    (hu : u ∈ selection i B) : gain u ≤ 4*log B := by
  obtain ⟨hp,hr⟩ := mem_selection.mp hu
  have h1 : (u.1:ℝ) ≤ (u.1:ℝ)^(u.2+1) := by exact_mod_cast (power_lot hp).1
  have h2 : (u.1:ℝ) ≤ B^4 :=
    (h1.trans (rate_power hp hr)).trans (by linarith [box_power hb])
  have h3 := log_le_log (show (0:ℝ) < u.1 by linarith [cast_ge hp]) h2
  rw [log_pow] at h3
  norm_num [gain] at h3 ⊢
  exact h3

structure Anchor (i : Bool) (n : ℕ) (B : ℝ) (S : Finset Lot) : Prop where
  hin : must i B ⊆ S
  hout : S ⊆ selection i B
  room : outlay i S ≤ n
  left : (n:ℝ)-outlay i S ≤ 4 * log B * B
  optimum_at : dual i n B = profit S + ((n:ℝ)-outlay i S)/B

theorem anchor {i : Bool} {n : ℕ} {B : ℝ} (hb : 16 ≤ B) (h : Crossing i n B) :
    ∃ S, Anchor i n B S := by
  obtain ⟨S,h1,h2,h3,u,hu,hh⟩ := crossing_subset h
  refine ⟨S,h1,h2,h3,?_,?_⟩
  · have hp := mem_selection.mp hu
    have hf := (rate_iff hp.1).mp hp.2
    linarith [mul_le_mul_of_nonneg_right (selected_gain hb hu) h.nonneg]
  have hb' : 0 < B := by linarith
  have he : balance i B (selection i B) = balance i B S :=
    le_antisymm (best_balance hb' (selection_valid i B) h1 h2)
      (balance_max i hb' (fun u hu => selection_valid i B u (h2 hu)))
  rw [dual,he,balance_eq,sub_div]
  ring

theorem budget_logs {i : Bool} {n : ℕ} {B : ℝ}
    (hn : 16 ≤ n) (hb : 16 ≤ B) (h : Crossing i n B) :
    log (log B)-1 ≤ log (log n) ∧ log (log n) ≤ log (log B)+12 := by
  have hn' : (16:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (1:ℝ) < n := by linarith
  have hp' := zero_lt_one.trans hp
  have hl := log_pos hp
  have hl' : 0 < log B := log_pos (by linarith)
  have h1 : log B ≤ 2 * log n := by
    have h2 : B ≤ (n:ℝ)^2 := h.up.trans (by nlinarith)
    have h3 := log_le_log (show 0 < B by linarith) h2
    rw [log_pow] at h3
    norm_num at h3
    exact h3
  have h2 : log n ≤ 12 * log B := by
    have h4 : (n:ℝ) ≤ (B^4)^3 := by
      refine (h.over.le.trans (total_le i B)).trans ?_
      have h0 : 0 ≤ box B+1 := by unfold box; positivity
      gcongr
      exact box_power hb
    have ht := log_le_log hp' h4
    rw [log_pow,log_pow] at ht
    push_cast at ht
    linarith
  have h3 := log_le_log hl' h1
  have h4 := log_le_log hl h2
  rw [log_mul (by norm_num) hl.ne'] at h3
  rw [log_mul (by norm_num) hl'.ne'] at h4
  exact ⟨by linarith [Sieve.log_two_bounds.2],
    by linarith [log_le_self (show (0:ℝ) ≤ 12 by norm_num)]⟩

end MaxOrder.Packing
