module

public import NicolasBlock
public import LogTwo
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section
namespace MaxOrder.Sieve
open Finset

open Real

/-- All primes through an integral dyadic cutoff. -/
def smallSum (Z : ℝ) (s N : ℕ) : ℝ :=
  ∑ p ∈ Ioc 1 (2^N) with Nat.Prime p, term Z s p

theorem split_block (Z : ℝ) (s j : ℕ) :
    block (2^j) Z s = smallSum Z s (j+1) - smallSum Z s j := by
  have hh := Nat.one_le_pow j 2 (by decide)
  have hd : Disjoint (Ioc 1 (2^j)) (Ioc (2^j) (2*2^j)) := by
    rw [Finset.disjoint_left]
    intro n hn hn'
    exact not_lt_of_ge (mem_Ioc.mp hn).2 (mem_Ioc.mp hn').1
  have hu : Ioc 1 (2^(j+1)) = Ioc 1 (2^j) ∪ Ioc (2^j) (2*2^j) := by
    ext n
    simp only [mem_union, mem_Ioc, pow_succ]
    omega
  unfold block smallSum
  rw [hu, sum_filter, sum_filter, sum_filter, sum_union hd]
  abel

theorem small_split (Z : ℝ) (s N : ℕ) :
    smallSum Z s N = ∑ j ∈ range N, block (2^j) Z s := by
  simp_rw [split_block]
  rw [sum_range_sub]
  simp [smallSum]

theorem offset_any {s p : ℕ} (hs : s ≤ 2) (hp : p.Prime) :
    0 ≤ offset s p ∧ offset s p ≤ log 4 := by
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hq : (1:ℝ) / p ≤ 1/2 := by gcongr
  have h : (2:ℝ)⁻¹ ≤ 1 - 1 / (p:ℝ) := by linarith
  have hlo := log_le_log (by positivity) h
  rw [log_inv] at hlo
  have hhi := log_le_sub_one_of_pos (show 0 < 1 - 1 / (p:ℝ) by linarith)
  have hc : 0 ≤ -log (1 - 1 / (p:ℝ)) := by
    have : (0:ℝ) ≤ 1 / p := by positivity
    linarith
  unfold offset
  rw [neg_mul, ← mul_neg]
  constructor
  · exact mul_nonneg (by positivity) hc
  · calc
      _ ≤ (2:ℝ) * log 2 :=
        mul_le_mul (by exact_mod_cast hs) (by linarith) hc (by norm_num)
      _ = _ := by rw [show (4:ℝ) = 2*2 by norm_num, log_mul (by norm_num) (by norm_num)]; ring

theorem level_any {s p : ℕ} {Z : ℝ} (hs : s ≤ 2) (hp : p.Prime)
    (hz : log p + 1 ≤ Z) : 1 ≤ level Z s p := by
  have hq : log 2 ≤ log p := log_le_log (by norm_num) (by exact_mod_cast hp.two_le)
  have hl := log_two_bounds
  have he := log_le_log (show 0 < (2:ℝ)⁻¹ by norm_num)
    (show (2:ℝ)⁻¹ ≤ log p by linarith)
  rw [log_inv] at he
  unfold level
  rw [one_le_div (by linarith : 0 < log p)]
  linarith [(offset_any hs hp).1]

theorem trivial_term {s p P : ℕ} {Z : ℝ} (hs : s ≤ 2) (hp : p.Prime)
    (hP : 0 < P) (hi : p ∈ Ioc P (2*P)) (hz : log (2 * (P:ℝ)) + 1 ≤ Z) :
    term Z s p ≤ 4 / (P:ℝ) * log p := by
  have hpos : (0:ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hl : 0 < log p := log_pos (by exact_mod_cast hp.one_lt)
  have h : log p + 1 ≤ Z := by
    have hh : (p:ℝ) ≤ 2 * (P:ℝ) := by exact_mod_cast (mem_Ioc.mp hi).2
    exact (add_le_add_left (log_le_log hpos hh) _).trans hz
  have he : exp (offset s p) ≤ 4 :=
    (exp_le_exp.mpr (offset_any hs hp).2).trans (by rw [Real.exp_log (by norm_num : (0:ℝ)<4)])
  have hf : exp (-(Int.fract (level Z s p) * log p)) ≤ 1 :=
    exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (Int.fract_nonneg _) hl.le))
  have hq : (P:ℝ) ≤ p := by exact_mod_cast (mem_Ioc.mp hi).1.le
  rw [term_identity hp.pos hl (level_any hs hp h)]
  calc
    _ ≤ log p * 4 / P * 1 := by gcongr
    _ = _ := by ring

theorem trivial_block {P s : ℕ} {Z : ℝ} (hP : 0 < P) (hs : s ≤ 2)
    (hz : log (2 * (P:ℝ)) + 1 ≤ Z) :
    block P Z s ≤ 16 := by
  have hφ : (∑ p ∈ Ioc P (2*P) with Nat.Prime p, log p) ≤ 4 * P := by
    calc
      _ ≤ Chebyshev.theta (↑(2 * P : ℕ)) := by
        unfold Chebyshev.theta
        rw [Nat.floor_natCast]
        apply sum_le_sum_of_subset_of_nonneg
        · exact filter_subset_filter _ (Ioc_subset_Ioc_left (by omega))
        · exact fun _ _ _ => log_natCast_nonneg _
      _ ≤ log 4 * (↑(2*P : ℕ) : ℝ) := Chebyshev.theta_le_log4_mul_x (by positivity)
      _ ≤ _ := by
        have h4 : log 4 ≤ 2 := by
          rw [show (4:ℝ) = 2*2 by norm_num, log_mul (by norm_num) (by norm_num)]
          linarith [log_two_bounds.2]
        rw [Nat.cast_mul, Nat.cast_ofNat]
        nlinarith [mul_le_mul_of_nonneg_right h4 (show (0:ℝ) ≤ P by positivity)]
  calc
    _ ≤ ∑ p ∈ Ioc P (2*P) with Nat.Prime p, 4 / (P:ℝ) * log p := by
      apply sum_le_sum
      intro p hp
      exact trivial_term hs (mem_filter.mp hp).2 hP (mem_filter.mp hp).1 hz
    _ ≤ 4 / (P:ℝ) * (4 * P) := by rw [← mul_sum]; gcongr
    _ = _ := by field_simp; ring

theorem log_power_two (j : ℕ) :
    (j:ℝ)/2 ≤ log (↑(2^j:ℕ) : ℝ) ∧ log (↑(2^j:ℕ) : ℝ) ≤ j := by
  rw [Nat.cast_pow, Nat.cast_ofNat, log_pow]
  have := mul_le_mul_of_nonneg_left log_two_bounds.1 (Nat.cast_nonneg (α := ℝ) j)
  have := mul_le_mul_of_nonneg_left log_two_bounds.2 (Nat.cast_nonneg (α := ℝ) j)
  constructor <;> linarith

/-- A bound for every prime through 2^N. The analytic premise is imposed only
on the dyadic intervals with index at least k. -/
theorem small_bound {k N s : ℕ} {Z : ℝ}
    (hk : 6000 ≤ k) (hkN : k ≤ N) (hz : (N:ℝ) + 1 ≤ Z) (hs : s ≤ 2)
    (hc : ∀ j ∈ Ico k N, Cancellation (2^j) (fun p => Z / log p)) :
    smallSum Z s N ≤ 16 * (k:ℝ) + 61696 * (1 + log N) := by
  have hsmall : (∑ j ∈ range k, block (2^j) Z s) ≤ 16 * (k:ℝ) := by
    calc
      _ ≤ ∑ _j ∈ range k, (16:ℝ) := by
        apply sum_le_sum
        intro j hj
        apply trivial_block (by positivity) hs
        have hh : j+1 ≤ N := (mem_range.mp hj).trans_le hkN
        have hu : (↑(j+1:ℕ):ℝ) ≤ N := by exact_mod_cast hh
        have hpow := (log_power_two (j+1)).2
        rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat] at hpow
        linarith
      _ = _ := by rw [sum_const, nsmul_eq_mul, card_range, mul_comm]
  have hlarge : (∑ j ∈ Ico k N, block (2^j) Z s) ≤ 61696 * (1 + log N) := by
    calc
      _ ≤ ∑ j ∈ Ico k N, (61696:ℝ) * (1 / (j:ℝ)) := by
        apply sum_le_sum
        intro j hj
        obtain ⟨hkj, hjN⟩ := mem_Ico.mp hj
        have hj0 : (6000:ℝ) ≤ j := by exact_mod_cast hk.trans hkj
        have hu : (j:ℝ) ≤ N := by exact_mod_cast hjN.le
        obtain ⟨ha,hb⟩ := log_power_two j
        have hl : 3000 ≤ log (↑(2^j:ℕ)) := by linarith
        refine (block_bound (by positivity) hs hl (by linarith) (hc j hj)).trans ?_
        rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by linarith) (by linarith)]
        linarith
      _ ≤ 61696 * H N := by
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 61696)
        apply sum_le_sum_of_subset_of_nonneg
        · intro i hi
          obtain ⟨hi1,hi2⟩ := mem_Ico.mp hi
          exact mem_Icc.mpr ⟨by omega, hi2.le⟩
        · intro i _ _
          positivity
      _ ≤ _ := by rw [H_eq]; gcongr; exact harmonic_le_one_add_log N
  rw [small_split, ← sum_range_add_sum_Ico _ hkN]
  exact add_le_add hsmall hlarge

end MaxOrder.Sieve
