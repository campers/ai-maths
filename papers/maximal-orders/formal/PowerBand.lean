module

public import WeightedAbel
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

/-- The unweighted sum for a single integer exponent. -/
def mass (j : ℕ) (S : Finset ℕ) := ∑ p ∈ S, (p:ℝ)^(j-1)

theorem primes_mem {p : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    p ∈ primes a b ↔ a < (p:ℝ) ∧ (p:ℝ) ≤ b ∧ p.Prime := by
  simp only [primes, mem_filter, mem_Ioc, Nat.floor_lt ha,
    Nat.le_floor_iff (ha.trans hab), and_assoc]

theorem mass_small {j : ℕ} {S : Finset ℕ} {a : ℝ} (hj : 1 ≤ j) (ha : 0 ≤ a)
    (hS : ∀ p ∈ S, 0 < p ∧ (p:ℝ) ≤ a) : mass j S ≤ a^j := by
  have hc : S ⊆ Ioc 0 ⌊a⌋₊ :=
    fun p hp => mem_Ioc.mpr ⟨(hS p hp).1, Nat.le_floor (hS p hp).2⟩
  calc
    _ ≤ ∑ _p ∈ S, a^(j-1) := by
      apply sum_le_sum
      intro p hp
      gcongr
      exact (hS p hp).2
    _ = (S.card:ℝ)*a^(j-1) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ a*a^(j-1) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hh := card_le_card hc
      rw [Nat.card_Ioc, Nat.sub_zero] at hh
      exact (Nat.cast_le.mpr hh).trans (Nat.floor_le ha)
    _ = _ := by rw [← pow_succ', Nat.sub_add_cancel hj]

theorem mass_mono {j : ℕ} {S T : Finset ℕ} (h : S ⊆ T) : mass j S ≤ mass j T :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by positivity)

theorem mass_cover {j : ℕ} {S : Finset ℕ} {a b : ℝ}
    (hj : 1 ≤ j) (ha : 0 ≤ a) (hab : a ≤ b)
    (h : ∀ p ∈ S, p.Prime ∧ (p:ℝ) ≤ b) :
    mass j S ≤ a^j + mass j (primes a b) := by
  have hl : mass j (S.filter (fun p => (p:ℝ) ≤ a)) ≤ a^j := by
    apply mass_small hj ha
    intro p hp
    obtain ⟨hm,hp'⟩ := mem_filter.mp hp
    exact ⟨(h p hm).1.pos,hp'⟩
  have hu : (S.filter (fun p : ℕ => ¬(p:ℝ) ≤ a)) ⊆ primes a b := by
    intro p hp
    obtain ⟨hm,hp'⟩ := mem_filter.mp hp
    exact (primes_mem ha hab).mpr ⟨lt_of_not_ge hp',(h p hm).2,(h p hm).1⟩
  have he := add_le_add hl (mass_mono (j := j) hu)
  unfold mass at *
  rwa [sum_filter_add_sum_filter_not] at he

theorem log_mass {j : ℕ} {a b L U : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hl : L ≤ log a) (hu : log b ≤ U) :
    L * mass j (primes a b) ≤ weighted j a b ∧
    weighted j a b ≤ U * mass j (primes a b) := by
  unfold weighted mass
  rw [mul_sum, mul_sum]
  constructor
  · apply sum_le_sum
    intro p hp
    have hs := (primes_mem ha.le hab).mp hp
    rw [mul_comm L]
    gcongr
    exact hl.trans (log_le_log ha hs.1.le)
  · apply sum_le_sum
    intro p hp
    have hs := (primes_mem ha.le hab).mp hp
    rw [mul_comm U]
    gcongr
    exact (log_le_log (ha.trans hs.1) hs.2.1).trans hu

/-- V will be Z/j and B the normalization exp Z. -/
structure Band (j : ℕ) (a b V B ε δ q : ℝ) : Prop where
  hj : 2 ≤ j
  ha : 0 < a
  hab : a ≤ b
  hv : 1 ≤ V
  hB : 0 < B
  he : 0 ≤ ε
  hd : 0 < δ
  hd' : δ ≤ 1/10
  hq : q ≤ 2
  small : 8*ε*j ≤ δ
  lo : a^j ≤ ε*B
  hi : b^j = q*B*V
  left : (1-δ)*V ≤ log a
  right : log b ≤ (1+δ)*V
  pnt : ∀ t ∈ Set.Icc a b, |theta t - t| ≤ ε*t

namespace Band

variable {j : ℕ} {a b V B ε δ q : ℝ}

theorem negligible (h : Band j a b V B ε δ q) : (j:ℝ)*a^j ≤ δ*B := by
  have ht := mul_le_mul_of_nonneg_left h.lo (Nat.cast_nonneg (α := ℝ) j)
  have hε := h.he
  have hu := mul_le_mul_of_nonneg_right h.small h.hB.le
  have hp := h.hB
  linarith [show 0 ≤ ε*j*B by positivity]

theorem error (h : Band j a b V B ε δ q) :
    |(j:ℝ)*weighted j a b - q*B*V| ≤ δ*B*V := by
  have hj0 : (0:ℝ) < j := Nat.cast_pos.mpr (by have := h.hj; omega)
  have he := weighted_error h.hj h.ha.le h.hab h.he h.pnt
  have h1 := mul_le_mul_of_nonneg_left he hj0.le
  rw [← abs_of_pos hj0] at h1 -- rewritten below with a single absolute value
  rw [← abs_mul, abs_of_pos hj0, mul_sub, mul_div_cancel₀ _ hj0.ne', h.hi] at h1
  have h2 := mul_le_mul_of_nonneg_right h.small (mul_nonneg h.hB.le
    (zero_le_one.trans h.hv))
  have h3 := mul_le_mul_of_nonneg_left h.hq (mul_nonneg (mul_nonneg
    (mul_nonneg hj0.le h.he) h.hB.le) (zero_le_one.trans h.hv))
  have h4 : a^j ≤ (j:ℝ)*ε*B*V := by
    have hj1 : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by have := h.hj; omega)
    apply h.lo.trans
    have hb0 := h.hB
    have he0 := h.he
    calc
      _ = (1:ℝ)*ε*B*1 := by ring
      _ ≤ _ := by gcongr; exact h.hv
  have h5 := pow_nonneg h.ha.le j
  rw [abs_le] at h1 ⊢
  constructor <;> linarith

theorem lower (h : Band j a b V B ε δ (1-δ)) {S : Finset ℕ}
    (hh : primes a b ⊆ S) :
    (1-3*δ)*(B/j) ≤ mass j S := by
  have hv := zero_lt_one.trans_le h.hv
  have hb := h.hB
  have hd := h.hd
  have hj0 : (0:ℝ) < j := Nat.cast_pos.mpr (by have := h.hj; omega)
  have he := (abs_le.mp h.error).1
  have hl := (log_mass (j := j) h.ha h.hab h.left h.right).2
  have hu := mul_le_mul_of_nonneg_left hl hj0.le
  refine le_trans ?_ (mass_mono hh)
  rw [← mul_div_assoc, div_le_iff₀ hj0]
  apply le_of_mul_le_mul_left _ (show 0 < (1+δ)*V by positivity)
  linarith [show 0 ≤ δ^2*B*V by positivity]

theorem upper (h : Band j a b V B ε δ (1+3*δ)) {S : Finset ℕ}
    (hh : ∀ p ∈ S, p.Prime ∧ (p:ℝ) ≤ b) :
    mass j S ≤ (1+7*δ)*(B/j) := by
  have hv := zero_lt_one.trans_le h.hv
  have hb := h.hB
  have h0 := h.hj
  have hd := h.hd
  have hm : 0 < 1-δ := by linarith [h.hd']
  have hj0 : (0:ℝ) < j := Nat.cast_pos.mpr (by omega)
  have he := (abs_le.mp h.error).2
  have hl := (log_mass (j := j) h.ha h.hab h.left h.right).1
  have hu := mul_le_mul_of_nonneg_left hl hj0.le
  have ht : mass j (primes a b)*j ≤ (1+6*δ)*B := by
    apply le_of_mul_le_mul_left _ (show 0 < (1-δ)*V by positivity)
    linarith [mul_le_mul_of_nonneg_right h.hd' (show 0 ≤ δ*B*V by positivity),
      show 0 ≤ δ*B*V by positivity]
  refine (mass_cover (j := j) (by omega) h.ha.le h.hab hh).trans ?_
  rw [← mul_div_assoc, le_div_iff₀ hj0]
  linarith [h.negligible]

end Band
end MaxOrder.Main
