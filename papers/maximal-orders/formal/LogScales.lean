module

public import LogSums
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section
namespace MaxOrder.Osc
open Finset Real

/-!
# A single derivative order on all large dyadic blocks

Write R = log Z and d = k+1. Choosing d near log R / log 4
allows a loss 2^k in differencing. The lower endpoint of the
nontrivial range is log P = 5 R/d.
-/

theorem power_budget {d : ℕ} (hd : 100 ≤ d) :
    4096*(d:ℝ)^4 ≤ 2^d := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ d hd ih =>
    have h : (100:ℝ) ≤ d := by exact_mod_cast hd
    rw [Nat.cast_add, Nat.cast_one, pow_succ (2:ℝ)]
    calc
      _ ≤ 4096*((11/10)*(d:ℝ))^4 := by gcongr; linarith
      _ ≤ 4096*(d:ℝ)^4*2 := by
        rw [mul_pow]
        linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) d) 4]
      _ ≤ _ := by gcongr

theorem log_budget {d : ℕ} {R t : ℝ} (hd : 100 ≤ d)
    (hl : 4^d ≤ R) (he : R = 8*(d:ℝ)^2*t) :
    512*(d:ℝ)^2 * 2^d ≤ t := by
  have h0 : (100:ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (0:ℝ) < d := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < 8*(d:ℝ)^2 by positivity)
  calc
    _ = 4096*(d:ℝ)^4 * 2^d := by ring
    _ ≤ 2^d * 2^d := by gcongr; exact power_budget hd
    _ = 4^d := by rw [← mul_pow]; norm_num
    _ ≤ _ := he ▸ hl

theorem scale_facts {k : ℕ} {R t : ℝ} (hd : 100 ≤ k+1)
    (hl : 4^(k+1) ≤ R) (he : R = 8*((k:ℝ)+1)^2*t) :
    1 ≤ t ∧ 512*((k:ℝ)+1)^2 ≤ t / 2^k ∧ t / 2^k ≤ t := by
  have h := log_budget hd hl (by push_cast; exact he)
  rw [Nat.cast_add, Nat.cast_one, pow_succ (2:ℝ)] at h
  have h2 : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  have h3 : 1 ≤ 512*((k:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 512*((k:ℝ)+1)^2)
  have ht : 1 ≤ t := by linarith
  refine ⟨ht, ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity)]
    linarith
  · exact div_le_self (by linarith) h2

theorem log_lifts {k : ℕ} {L R : ℝ}
    (hr : log R ≤ 4*((k:ℝ)+1)) (hL : 1 ≤ L) (hU : L ≤ R^3) :
    log L ≤ 12*((k:ℝ)+1) ∧ log (L+2) ≤ 2+12*((k:ℝ)+1) := by
  have hl := zero_lt_one.trans_le hL
  have hc := log_le_log hl hU
  rw [log_pow] at hc
  norm_num at hc
  have h3 := log_le_log (show 0 < L+2 by linarith) (show L+2 ≤ 3*L by linarith)
  rw [log_mul (by norm_num) hl.ne'] at h3
  constructor
  · linarith
  · linarith [log_le_sub_one_of_pos (show (0:ℝ) < 3 by norm_num)]

theorem phase_prices {k : ℕ} {L R t : ℝ}
    (hr : log R ≤ 4*((k:ℝ)+1)) (hL : 1 ≤ L) (hU : L ≤ R^3)
    (ht : 512*((k:ℝ)+1)^2 ≤ t) :
    3^(k+1)*(L+2)^2 ≤ exp t ∧ 8*L*((2:ℝ)*k+3)^k ≤ exp t ∧ 8*L^5 ≤ exp t := by
  obtain ⟨ha,hb⟩ := log_lifts hr hL hU
  have hl := zero_lt_one.trans_le hL
  have hk := Nat.cast_nonneg (α := ℝ) k
  have h3 := log_le_sub_one_of_pos (show (0:ℝ) < 3 by norm_num)
  have h8 := log_le_sub_one_of_pos (show (0:ℝ) < 8 by norm_num)
  have hd := log_le_sub_one_of_pos (show 0 < (2:ℝ)*k+3 by positivity)
  have hdk := mul_le_mul_of_nonneg_left hd hk
  have h3k := mul_le_mul_of_nonneg_left h3 hk
  refine ⟨?_,?_,?_⟩
  · rw [← log_le_iff_le_exp (by positivity), log_mul (by positivity) (by positivity),
      log_pow, log_pow]
    push_cast
    nlinarith
  · rw [← log_le_iff_le_exp (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) hl.ne', log_pow]
    nlinarith
  · rw [← log_le_iff_le_exp (by positivity), log_mul (by positivity) (by positivity), log_pow]
    push_cast
    nlinarith

/-- Uniform for the entire family of progressions and all frequencies
in the sieve. The only assumptions concern sizes. -/
theorem cancel_log {P k : ℕ} {L R : ℝ}
    (hd : 100 ≤ k+1) (hl : 4^(k+1) ≤ R) (hr : log R ≤ 4*((k:ℝ)+1))
    (hP : 0 < P) (hlog : log P = L) (hL : 1 ≤ L)
    (hw : 5*R ≤ ((k:ℝ)+1)*L) (hU : L ≤ R^3) :
    Sieve.Cancellation P (fun p => exp R / log p) := by
  let t := R / (8*((k:ℝ)+1)^2)
  have he : R = 8*((k:ℝ)+1)^2*t := by
    rw [show t = R / (8*((k:ℝ)+1)^2) from rfl, mul_div_cancel₀ _ (by positivity)]
  obtain ⟨ht,ht0,ht1⟩ := scale_facts hd hl he
  have hW : 40*((k:ℝ)+1)*t ≤ L := by
    apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ)+1 by positivity)
    linarith
  obtain ⟨h1,h2,h3⟩ := phase_prices hr hL hU ht0
  intro m hm hm' h hh hh'
  change (m:ℝ) ≤ exp (log P / 5) at hm'
  change (h:ℝ) ≤ log P at hh'
  rw [hlog] at hm' hh'
  have hi := log_interval hP hm hm' hh hh' hlog hL ht he hW
    (h1.trans (exp_le_exp.mpr ht1)) (h2.trans (exp_le_exp.mpr ht1))
  unfold Sieve.wave at hi
  rw [← hlog] at h3 hL
  exact hi.trans (saved hL h3)

end MaxOrder.Osc
