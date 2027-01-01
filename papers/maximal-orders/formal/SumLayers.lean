module

public import ThetaInput
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section
namespace MaxOrder.Main
open Finset Real

def last (R Z : ℝ) := ⌊16*Z / R^3⌋₊

def series (K : ℕ) : ℝ := ∑ j ∈ Icc 2 K, 1/(j:ℝ)
def amount (Z : ℝ) (r p : ℕ) := (p:ℝ)^(⌊Sieve.level Z r p⌋₊-1)
def primeSum (x Z : ℝ) (r : ℕ) := ∑ p ∈ primes 1 x, amount Z r p

def middle (x Z : ℝ) (r K : ℕ) :=
  (primes 1 x).filter fun p => ⌊Sieve.level Z r p⌋₊ ∈ Icc 2 K

theorem series_eq {K : ℕ} (hk : 1 ≤ K) : series K = Sieve.H K - 1 := by
  unfold Sieve.H series
  rw [← add_sum_Ioc_eq_sum_Icc hk, ← Icc_succ_left_eq_Ioc]
  simp

theorem group_sum (x Z : ℝ) (r K : ℕ) :
    (∑ p ∈ middle x Z r K, amount Z r p) =
      ∑ j ∈ Icc 2 K, mass j (slice x Z r j) := by
  have hh (p : ℕ) (hp : p ∈ middle x Z r K) :
      ⌊Sieve.level Z r p⌋₊ ∈ Icc 2 K := (mem_filter.mp hp).2
  rw [← sum_fiberwise_of_maps_to hh]
  apply sum_congr rfl
  intro j hj
  unfold mass
  apply sum_congr
  · ext p
    simp only [slice, middle, mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.symm ▸ hj⟩,h.2⟩⟩
  · intro p hp
    rw [amount,(mem_filter.mp hp).2]

namespace Scale

variable {R Z B δ ε x : ℝ} {r : ℕ}

theorem kpos (s : Scale R Z B δ ε) : 1 ≤ 16*Z/R^3 := by
  rw [one_le_div (by have := s.rpos; positivity)]
  linarith [s.zlarge,s.zpos]

theorem klog (s : Scale R Z B δ ε) :
    R-3*log R ≤ log (16*Z/R^3) ∧ log (16*Z/R^3) ≤ R := by
  have hz := s.zpos
  have hp := s.rpos
  constructor
  · rw [log_div (by positivity) (by positivity),log_mul (by norm_num) hz.ne',s.zlog,log_pow]
    push_cast
    linarith [log_nonneg (by norm_num : (1:ℝ) ≤ 16)]
  · conv_rhs => rw [← s.zlog]
    apply log_le_log (by positivity)
    rw [div_le_iff₀ (by positivity)]
    have h : (16:ℝ) ≤ R^3 := by
      exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) s.hr 3)
    nlinarith

theorem series_range (s : Scale R Z B δ ε) :
    R - 3*log R - 1 ≤ series (last R Z) ∧ series (last R Z) ≤ R := by
  rw [last, series_eq (Nat.floor_pos.mpr s.kpos), Sieve.H_eq]
  have h1 := log_le_harmonic_floor _ (zero_le_one.trans s.kpos)
  have h2 := harmonic_floor_le_one_add_log _ s.kpos
  constructor <;> linarith [s.klog.1,s.klog.2]

theorem strip (s : Scale R Z B δ ε) {j : ℕ} (hj : j ∈ Icc 2 (last R Z)) :
    Strip R Z B δ ε (Z / j) j := by
  obtain ⟨hj1,hj2⟩ := mem_Icc.mp hj
  have hjp : (0:ℝ) < j := Nat.cast_pos.mpr (by omega)
  refine ⟨s,hj1,?_,mul_div_cancel₀ _ hjp.ne'⟩
  have hp := s.rpos
  have hu := (Nat.le_floor_iff (zero_le_one.trans s.kpos)).mp hj2
  rw [le_div_iff₀ (by positivity)] at hu
  rw [le_div_iff₀ hjp]
  linarith

theorem grouped (s : Scale R Z B δ ε) (hr : r ≤ 2) (h1 : 1 ≤ x)
    (hx : B ≤ x) (hx' : log x ≤ 2*Z) :
    (1-3*δ)*B*series (last R Z) ≤ ∑ p ∈ middle x Z r (last R Z), amount Z r p ∧
    (∑ p ∈ middle x Z r (last R Z), amount Z r p) ≤ (1+7*δ)*B*series (last R Z) := by
  rw [group_sum,series,mul_sum,mul_sum]
  constructor
  · apply sum_le_sum
    intro j hj
    rw [mul_assoc, mul_one_div]
    exact ((s.strip hj).slice_bounds hr h1 hx hx').1
  · apply sum_le_sum
    intro j hj
    rw [mul_assoc, mul_one_div]
    exact ((s.strip hj).slice_bounds hr h1 hx hx').2

theorem middle_price (s : Scale R Z B δ ε) (hr : r ≤ 2) (h1 : 1 ≤ x)
    (hx : B ≤ x) (hx' : log x ≤ 2*Z) :
    B*(R-3*log R-4) ≤ ∑ p ∈ middle x Z r (last R Z), amount Z r p ∧
    (∑ p ∈ middle x Z r (last R Z), amount Z r p) ≤ B*(R+7) := by
  obtain ⟨hl,hu⟩ := s.grouped hr h1 hx hx'
  obtain ⟨ha,hb⟩ := s.series_range
  have hd := mul_le_mul_of_nonneg_left hb s.dpos.le
  rw [s.hd] at hd
  constructor
  · refine le_trans ?_ hl
    rw [mul_right_comm _ B, mul_comm _ B]
    exact mul_le_mul_of_nonneg_left (by linarith) s.bpos.le
  · refine hu.trans ?_
    rw [mul_right_comm _ B, mul_comm _ B]
    exact mul_le_mul_of_nonneg_left (by linarith) s.bpos.le

theorem tail_log (s : Scale R Z B δ ε) {p : ℕ} (hr : r ≤ 2) (hp : p.Prime)
    (hx : log p ≤ 2*Z) (hj : last R Z < ⌊Sieve.level Z r p⌋₊) :
    log p ≤ R^3/4 := by
  let j := last R Z+1
  have hh := s.upper_log hp hr hx (by unfold j;omega : 1 ≤ j) hj
  have he : 16*Z/R^3 < (j:ℝ) := by
    rw [show j = ⌊16*Z/R^3⌋₊+1 by rfl, Nat.cast_add,Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have h0 := s.rpos
  rw [div_lt_iff₀ (by positivity)] at he
  have hj' : (0:ℝ) < j := Nat.cast_pos.mpr (by unfold j;omega)
  apply le_of_mul_le_mul_left _ hj'
  linarith [s.zsize]

theorem one_log {p : ℕ} (hr : r ≤ 2) (hp : p.Prime)
    (hj : ⌊Sieve.level Z r p⌋₊ < 2) :
    Z/4 ≤ log p := by
  have hh : ¬ 2 ≤ ⌊Sieve.level Z r p⌋₊ := not_le.mpr hj
  rw [level_iff hp (by decide),Nat.cast_ofNat,not_le] at hh
  have hq : log 2 ≤ log p := log_le_log (by norm_num) (by exact_mod_cast hp.two_le)
  have hl := Sieve.log_two_bounds
  have he := log_le_log (show 0 < (2:ℝ)⁻¹ by norm_num)
    (show (2:ℝ)⁻¹ ≤ log p by linarith)
  rw [log_inv] at he
  linarith [(Sieve.offset_any hr hp).1]

end Scale
end MaxOrder.Main
