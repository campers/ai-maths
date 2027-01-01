module

public import Maxima
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section
namespace MaxOrder.Doubles
open Finset Real Packing

def width (p : ℕ) := log ((p:ℝ)/(p-1))
def mass (p : ℕ) := width p / log p

theorem logp {p : ℕ} (hp : p.Prime) : 0 < log p := log_pos (by exact_mod_cast hp.one_lt)

theorem width_bounds {p : ℕ} (hp : p.Prime) :
    0 < width p ∧ width p ≤ 1/((p:ℝ)-1) ∧ width p ≤ log p := by
  have h := cast_ge hp
  have h1 : 0 < (p:ℝ)-1 := by linarith
  have h2 : 1 < (p:ℝ)/(p-1) := by rw [lt_div_iff₀ h1];linarith
  refine ⟨log_pos h2,?_,log_le_log (by positivity) ?_⟩
  · have he : (p:ℝ)/(p-1)-1 = 1/((p:ℝ)-1) := by field_simp;ring
    exact (log_le_sub_one_of_pos (by positivity)).trans_eq he
  rw [div_le_iff₀ h1]
  nlinarith

theorem mass_pos {p : ℕ} (hp : p.Prime) : 0 < mass p :=
  div_pos (width_bounds hp).1 (logp hp)

theorem mass_le {p : ℕ} (hp : p.Prime) :
    mass p ≤ 1/(((p:ℝ)-1)*log p) := by
  rw [mass,← div_div]
  exact div_le_div_of_nonneg_right (width_bounds hp).2.1 (logp hp).le

/-- Integer majorants in millionths. -/
def micros (p : ℕ) := 800000000 / (69 * Nat.log 2 (p^8) * (p-1)) + 1

theorem micros_le {p : ℕ} (hp : p.Prime) :
    1000000 * mass p ≤ micros p := by
  let j := Nat.log 2 (p^8)
  have hj : 0 < j := Nat.log_pos (by decide)
    (hp.two_le.trans (Nat.le_self_pow (by decide : 8 ≠ 0) p))
  have he : (2:ℝ)^j ≤ (p:ℝ)^8 := by
    exact_mod_cast Nat.pow_log_le_self 2 (pow_ne_zero 8 hp.ne_zero)
  have hu := log_le_log (by positivity) he
  rw [log_pow,log_pow] at hu
  push_cast at hu
  have hc : 0 < 69*j*(p-1) := by have := hp.two_le; exact Nat.mul_pos (by positivity) (by omega)
  have hx : (800000000:ℝ) < 69*j*((p:ℝ)-1)*micros p := by
    have h := Nat.lt_mul_div_succ 800000000 hc
    change 800000000 < 69 * j * (p-1) * micros p at h
    have h' : (800000000:ℝ) < ((69 * j * (p-1) * micros p : ℕ) : ℝ) :=
      by exact_mod_cast h
    push_cast [Nat.cast_sub hp.one_le] at h'
    exact h'
  have hlog : 69*(j:ℝ) ≤ 800*log p := by nlinarith [log_two_gt_d9,Nat.cast_pos (α := ℝ) |>.mpr hj]
  have hp0 : 0 < (p:ℝ)-1 := by linarith [cast_ge hp]
  apply le_trans (mul_le_mul_of_nonneg_left (mass_le hp) (by norm_num))
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (mul_pos hp0 (logp hp))]
  linarith [mul_le_mul_of_nonneg_right hlog (show 0 ≤ ((p:ℝ)-1)*micros p by positivity)]

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
theorem micros_sum : (∑ p ∈ (Ioc 4 128).filter Nat.Prime, micros p) ≤ 480000 := by
  decide +kernel

theorem mass_small {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime ∧ 5 ≤ p ∧ p ≤ 128) :
    ∑ p ∈ S, mass p ≤ 48/100 := by
  have h : S ⊆ (Ioc 4 128).filter Nat.Prime := fun p hp =>
    mem_filter.mpr ⟨mem_Ioc.mpr (hs p hp).2,(hs p hp).1⟩
  have he : (∑ p ∈ S, micros p) ≤ 480000 :=
    (sum_le_sum_of_subset_of_nonneg h (fun p _ _ => Nat.zero_le _)).trans micros_sum
  have he' : (∑ p ∈ S, (micros p:ℝ)) ≤ 480000 := by exact_mod_cast he
  have h2 : 1000000 * ∑ p ∈ S, mass p ≤ 480000 := by
    rw [mul_sum]
    exact (sum_le_sum (fun p hp => micros_le (hs p hp).1)).trans he'
  linarith

end MaxOrder.Doubles
