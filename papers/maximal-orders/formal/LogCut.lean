module

public import LogScales
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section
namespace MaxOrder.Sieve
open Finset Real

theorem dyadic_sum {k d N s : ℕ} {R : ℝ}
    (hd : 100 ≤ d) (hl : 4^d ≤ R) (hr : log R ≤ 4*d)
    (hk : 6000 ≤ k) (hkN : k ≤ N) (hz : (N:ℝ) + 1 ≤ exp R) (hs : s ≤ 2)
    (hw : 10*R ≤ (d:ℝ)*k) (hu : (N:ℝ) ≤ R^3) :
    smallSum (exp R) s N ≤ 16 * (k:ℝ) + 61696 * (1 + log N) := by
  cases d with
  | zero => omega
  | succ d =>
    push_cast at hr hw
    apply small_bound hk hkN hz hs
    intro j hj
    obtain ⟨h1,h2⟩ := mem_Ico.mp hj
    have hj0 : (6000:ℝ) ≤ k := by exact_mod_cast hk
    have hj1 : (k:ℝ) ≤ j := by exact_mod_cast h1
    have hj2 : (j:ℝ) ≤ N := by exact_mod_cast h2.le
    obtain ⟨h3,h4⟩ := log_power_two j
    refine Osc.cancel_log hd hl hr (by positivity) rfl (by linarith) ?_ (h4.trans (hj2.trans hu))
    have ht := mul_le_mul_of_nonneg_left (by linarith : (k:ℝ)/2 ≤ log (↑(2^j:ℕ)))
      (by positivity : 0 ≤ (d:ℝ)+1)
    linarith

theorem choose_order {R : ℝ} (hr : 4^100 ≤ R) :
    ∃ d : ℕ, 100 ≤ d ∧ 4^d ≤ R ∧ log R ≤ 5/2*d ∧ 1000000*(d:ℝ)^2 ≤ R := by
  have hp : 0 < R := lt_of_lt_of_le (by positivity) hr
  have h4 : 0 < log 4 := log_pos (by norm_num)
  have h4u : log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2*2 by norm_num, log_mul (by norm_num) (by norm_num)]
    linarith [log_two_bounds.2]
  let d := ⌊log R / log 4⌋₊
  have hd : 100 ≤ d := by
    apply Nat.le_floor
    rw [le_div_iff₀ h4, ← log_pow]
    exact log_le_log (by positivity) hr
  have h100 : (100:ℝ) ≤ d := by exact_mod_cast hd
  have hl : 4^d ≤ R := by
    rw [← log_le_log_iff (by positivity) hp, log_pow, ← le_div_iff₀ h4]
    have hr1 : 1 < R := lt_of_lt_of_le (one_lt_pow₀ (by norm_num) (by decide)) hr
    exact Nat.floor_le (div_nonneg (log_pos hr1).le h4.le)
  refine ⟨d,hd,hl,?_,?_⟩
  · have hu : log R / log 4 < (d:ℝ)+1 := Nat.lt_floor_add_one _
    rw [div_lt_iff₀ h4] at hu
    nlinarith
  · have h2 : (2:ℝ)^d ≤ 4^d := by gcongr; norm_num
    refine le_trans ?_ ((Osc.power_budget hd).trans (h2.trans hl))
    have he : (250:ℝ) ≤ (d:ℝ)^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right he (sq_nonneg (d:ℝ))]

theorem cutoff_size {R : ℝ} (hr : 100 ≤ R) :
    R^3 / 2 ≤ (⌊R^3⌋₊:ℝ) ∧
    (⌊R^3⌋₊:ℝ) ≤ R^3 ∧ (⌊R^3⌋₊:ℝ) + 1 ≤ exp R := by
  have hp : 0 < R := by linarith
  have h3 : (100:ℝ)^3 ≤ R^3 := by gcongr
  have hf := Nat.floor_le (by positivity : 0 ≤ R^3)
  refine ⟨by linarith [Nat.lt_floor_add_one (R^3)],hf,?_⟩
  have he := pow_div_factorial_le_exp R hp.le 4
  norm_num [Nat.factorial] at he
  linarith [mul_le_mul_of_nonneg_right hr (pow_nonneg hp.le 3)]

theorem split_size {d : ℕ} {R : ℝ} (hd : 100 ≤ d) (hr : 100 ≤ R)
    (hb : 1000000*(d:ℝ)^2 ≤ R) :
    ∃ k : ℕ, 6000 ≤ k ∧ k ≤ ⌊R^3⌋₊ ∧ 10*R ≤ (d:ℝ)*k ∧ (d:ℝ)*k ≤ 10*R + d := by
  have hd0 : (100:ℝ) ≤ d := by exact_mod_cast hd
  have hp : (0:ℝ) < d := by linarith
  have hp' : 0 < R := by linarith
  let k := ⌈10*R/d⌉₊
  have hl : 10*R/d ≤ (k:ℝ) := Nat.le_ceil _
  have hu : (k:ℝ) < 10*R/d + 1 := Nat.ceil_lt_add_one (by positivity)
  rw [div_le_iff₀ hp, mul_comm (k:ℝ)] at hl
  rw [← sub_lt_iff_lt_add, lt_div_iff₀ hp] at hu
  refine ⟨k, ?_, ?_, hl, by linarith⟩
  · have he : (6000:ℝ) ≤ k := by
      apply le_of_mul_le_mul_left _ hp
      nlinarith
    exact_mod_cast he
  · apply Nat.le_floor
    have h1 := mul_le_mul_of_nonneg_left hd0 (Nat.cast_nonneg (α := ℝ) k)
    have h2 : (d:ℝ) ≤ R := by nlinarith
    have h3 : R ≤ R^3 := le_self_pow₀ (by linarith) (by decide)
    linarith

theorem total_price {R : ℝ} {k N d : ℕ} (hr : 100 ≤ R) (hd : 100 ≤ d)
    (hb : 1000000*(d:ℝ)^2 ≤ R) (hu : log R ≤ 5/2*d) (hk : (d:ℝ)*k ≤ 10*R+d)
    (hn : 0 < N) (hN : (N:ℝ) ≤ R^3) :
    16*(k:ℝ) + 61696*(1+log N) ≤ 512*R / log R := by
  have h100 : (100:ℝ) ≤ d := by exact_mod_cast hd
  have hlog := log_le_log (Nat.cast_pos.mpr hn : (0:ℝ) < N) hN
  rw [log_pow] at hlog
  push_cast at hlog
  have hp : 0 < log R := log_pos (by linarith)
  have hnp : (0:ℝ) ≤ log N := log_nonneg (by exact_mod_cast hn)
  rw [le_div_iff₀ hp]
  refine le_trans (mul_le_mul_of_nonneg_left hu (by positivity)) ?_
  nlinarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) d),
    mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) d)]

theorem fixed_sum {R : ℝ} {s : ℕ} (hr : 4^100 ≤ R) (hs : s ≤ 2) :
    smallSum (exp R) s ⌊R^3⌋₊ ≤ 512*R / log R := by
  obtain ⟨d,hd,h1,h2,h3⟩ := choose_order hr
  have h4 : 100 ≤ R := le_trans (by norm_num) hr
  obtain ⟨_,h5,h6⟩ := cutoff_size h4
  obtain ⟨k,h7,h8,h9,h10⟩ := split_size hd h4 h3
  exact (dyadic_sum hd h1 (by linarith [Nat.cast_nonneg (α := ℝ) d]) h7 h8 h6 hs h9 h5).trans
    (total_price h4 hd h3 h2 h10 (by omega) h5)

theorem below_cut {p : ℕ} {R : ℝ} (hp : p.Prime)
    (hr : 4^100 ≤ R) (hl : log p ≤ R^3/4) :
    p ∈ Ioc 1 (2^⌊R^3⌋₊) ∧ log p + 1 ≤ exp R := by
  obtain ⟨ha,_,hc⟩ := cutoff_size (le_trans (by norm_num) hr)
  have h := (log_power_two ⌊R^3⌋₊).1
  refine ⟨mem_Ioc.mpr ⟨hp.one_lt,?_⟩, by linarith [Nat.cast_nonneg (α := ℝ) ⌊R^3⌋₊]⟩
  have ht : log p ≤ log (↑(2^⌊R^3⌋₊:ℕ)) := by linarith
  have hp0 := hp.pos
  have hu := (log_le_log_iff (by positivity) (by positivity)).mp ht
  exact_mod_cast hu

theorem restricted_sum {S : Finset ℕ} {s : ℕ} {R : ℝ}
    (hr : 4^100 ≤ R) (hs : s ≤ 2)
    (hS : ∀ p ∈ S, p.Prime ∧ log p ≤ R^3/4) :
    ∑ p ∈ S, term (exp R) s p ≤ 512*R / log R := by
  refine le_trans ?_ (fixed_sum hr hs)
  unfold smallSum
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨h,h'⟩ := hS p hp
    exact mem_filter.mpr ⟨(below_cut h hr h').1,h⟩
  · intro p _ _
    unfold term
    positivity

/-- The small-prime estimate for both of Nicolas's sums. The first
conclusion guarantees that neither floor nor subtraction truncates. -/
theorem small_primes {S : Finset ℕ} {s : ℕ} {R : ℝ}
    (hr : 4^100 ≤ R) (hs : s ≤ 2)
    (hS : ∀ p ∈ S, p.Prime ∧ log p ≤ R^3/4) :
    (∀ p ∈ S, 1 ≤ level (exp R) s p) ∧
    (∑ p ∈ S, (p:ℝ)^(⌊level (exp R) s p⌋₊ - 1)) ≤ exp (exp R) * (512*R / log R) := by
  constructor
  · intro p hp
    obtain ⟨h,h'⟩ := hS p hp
    exact level_any hs h (below_cut h hr h').2
  · have hg := restricted_sum hr hs hS
    unfold term at hg
    rw [← sum_div, div_le_iff₀ (exp_pos _), mul_comm (512*R / log R)] at hg
    exact hg

end MaxOrder.Sieve
