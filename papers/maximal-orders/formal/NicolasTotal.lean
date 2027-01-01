module

public import SumLayers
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

open Chebyshev

/-- A common estimate for all primes of exponent at most one. -/
theorem bottom_bound {S : Finset ℕ} {r : ℕ} {Z B x : ℝ} (hz : 0 < Z)
    (h1 : 1 ≤ x) (hx : x ≤ 4*B*Z) (hr : r ≤ 2) (hS : S ⊆ primes 1 x)
    (hlo : ∀ p ∈ S, ⌊Sieve.level Z r p⌋₊ < 2) :
    ∑ p ∈ S, amount Z r p ≤ 32*B := by
  have hu : S ⊆ primes 0 x := by
    intro p hp
    obtain ⟨hl,hu,hp'⟩ := (primes_mem zero_le_one h1).mp (hS hp)
    exact (primes_mem le_rfl (zero_le_one.trans h1)).mpr ⟨zero_lt_one.trans hl,hu,hp'⟩
  have hs : ∑ p ∈ S, log p ≤ theta x := by
    rw [theta_eq_sum_Icc]
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨_,hu',hp'⟩ := (primes_mem zero_le_one h1).mp (hS hp)
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,Nat.le_floor hu'⟩,hp'⟩
    · intro p hp _
      exact log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_le)
  have hp : 0 ≤ x := zero_le_one.trans h1
  have h4 : log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2*2 by norm_num, log_mul (by norm_num) (by norm_num)]
    linarith [Sieve.log_two_bounds.2]
  apply le_of_mul_le_mul_left _ (show 0 < Z/4 by positivity)
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ S, log p := by
      apply sum_le_sum
      intro p h
      have hj := hlo p h
      rw [amount,show ⌊Sieve.level Z r p⌋₊ - 1 = 0 by omega, pow_zero, mul_one]
      exact Scale.one_log hr (mem_filter.mp (hu h)).2 hj
    _ ≤ theta x := hs
    _ ≤ 2*x := (theta_le_log4_mul_x hp).trans (mul_le_mul_of_nonneg_right h4 hp)
    _ ≤ _ := by linarith

namespace Scale

variable {R Z B δ ε x : ℝ} {r : ℕ}

theorem top_bound (s : Scale R Z B δ ε) (hR : 4^100 ≤ R) (hr : r ≤ 2)
    (h1 : 1 ≤ x) (hx : log x ≤ 2*Z) {S : Finset ℕ} (hS : S ⊆ primes 1 x)
    (ht : ∀ p ∈ S, last R Z < ⌊Sieve.level Z r p⌋₊) :
    ∑ p ∈ S, amount Z r p ≤ B*(512*R/log R) := by
  have hh (p : ℕ) (hp : p ∈ S) : p.Prime ∧ log p ≤ R^3/4 := by
    obtain ⟨ha,hb,hp'⟩ := (primes_mem zero_le_one h1).mp (hS hp)
    exact ⟨hp',s.tail_log hr hp' ((log_le_log (zero_lt_one.trans ha) hb).trans hx) (ht p hp)⟩
  rw [s.hb,s.hz]
  exact (Sieve.small_primes hR hr hh).2

theorem remainder (s : Scale R Z B δ ε) (hR : 4^100 ≤ R) (hr : r ≤ 2)
    (h1 : 1 ≤ x) (hx : log x ≤ 2*Z) (hu : x ≤ 4*B*Z)
    {S : Finset ℕ} (hS : S ⊆ primes 1 x)
    (ht : ∀ p ∈ S, ⌊Sieve.level Z r p⌋₊ ∉ Icc 2 (last R Z)) :
    ∑ p ∈ S, amount Z r p ≤ 32*B + B*(512*R/log R) := by
  rw [← sum_filter_add_sum_filter_not S (fun p => ⌊Sieve.level Z r p⌋₊ < 2)]
  apply add_le_add
  · exact bottom_bound s.zpos h1 hu hr (Subset.trans (filter_subset _ _) hS)
      (fun p hp => (mem_filter.mp hp).2)
  · apply s.top_bound hR hr h1 hx (Subset.trans (filter_subset _ _) hS)
    intro p hp
    obtain ⟨h,h'⟩ := mem_filter.mp hp
    have hg := ht p h
    rw [mem_Icc] at hg
    omega

theorem total_bounds (s : Scale R Z B δ ε) (hR : 4^100 ≤ R) (hr : r ≤ 2)
    (h1 : 1 ≤ x) (hx : B ≤ x) (hx' : log x ≤ 2*Z) (hu : x ≤ 4*B*Z) :
    B*(R-3*log R-4) ≤ primeSum x Z r ∧
    primeSum x Z r ≤ B*(R+39+512*R/log R) := by
  obtain ⟨hl,hg⟩ := s.middle_price hr h1 hx hx'
  constructor
  · refine hl.trans ?_
    apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    intro p _ _
    unfold amount
    positivity
  · rw [primeSum,← sum_filter_add_sum_filter_not (primes 1 x)
      (fun p => ⌊Sieve.level Z r p⌋₊ ∈ Icc 2 (last R Z))]
    refine le_trans (add_le_add hg (s.remainder hR hr h1 hx' hu (filter_subset _ _)
      (fun _ h => (mem_filter.mp h).2))) ?_
    exact le_of_eq (by ring)

theorem total_error (s : Scale R Z B δ ε) (hR : 4^100 ≤ R) (hr : r ≤ 2)
    (h1 : 1 ≤ x) (hx : B ≤ x) (hx' : log x ≤ 2*Z) (hu : x ≤ 4*B*Z) :
    |primeSum x Z r / B - R| ≤ 600*R / log R := by
  obtain ⟨hl,hg⟩ := s.total_bounds hR hr h1 hx hx' hu
  rw [mul_comm B, ← le_div_iff₀ s.bpos] at hl
  rw [mul_comm B, ← div_le_iff₀ s.bpos] at hg
  have ha : 0 < log R := log_pos (by linarith [s.hr])
  have hb : 1 ≤ R/log R := (one_le_div ha).mpr (by linarith [log_le_sub_one_of_pos s.rpos])
  have hc : log R ≤ 2*R/log R := by
    have he := pow_div_factorial_le_exp (log R) ha.le 2
    rw [exp_log s.rpos] at he
    norm_num [Nat.factorial] at he
    rw [le_div_iff₀ ha]
    linarith
  rw [mul_div_assoc] at hc
  rw [mul_div_assoc] at hg
  rw [abs_le,mul_div_assoc]
  constructor <;> linarith

end Scale
end MaxOrder.Main
