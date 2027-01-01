module

public import SpectrumTimeBounds

/-! For 0<c≤1/1856 the last ratio lies strictly between 5 and 201/40 at every crossing. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {d e θ φ c b N : ℝ} {n j : ℕ}


@[expose] def residual (c d θ : ℝ) (n : ℕ) :=
  second.T d θ n - 5 - c * second.endRatio d θ n

structure Cross (c d θ : ℝ) (n : ℕ) : Prop where
  parameter : c ∈ rangeC
  rate : d ∈ domain
  first : θ ∈ unit
  index : 1 ≤ n
  root : residual c d θ n = 0

theorem high_residual (hc : c ∈ rangeC) (hd : d ∈ domain) (he : θ ∈ unit)
    (ht : 201/40 ≤ second.T d θ n) : 0 < residual c d θ n := by
  unfold residual
  linarith only [ht,ratio_le hd he n,mul_le_mul_of_nonneg_right hc.2 (rp hd he n).le]

theorem stationary (θ : ℝ) (n : ℕ) :
    second.S second.D θ n = second.σ ∧ second.T second.D θ n = second.u := by
  induction n with
  | zero =>
    rw [T_start,headRatio,t,S,s]
    norm_num [second,Family.D]
  | succ n ih =>
    rw [T_pos_index (Nat.succ_pos n),cost_step,ih.1,ih.2]
    norm_num [second,Family.D]

theorem right_residual (hc : c ∈ rangeC) (he : θ ∈ unit) (n : ℕ) :
    residual c second.D θ n < 0 := by
  rw [residual,(stationary θ n).2]
  linarith only [mul_pos hc.1 (rp right_end he n),show second.u < 5 by norm_num [second]]

theorem start_low (he : θ ∈ unit) (hn : 1 ≤ n) : 5 ≤ second.T second.low θ n := by
  rw [T_pos_index hn,le_sub_iff_add_le,le_div_iff₀ (dp left_end)]
  exact le_trans (by norm_num [second,low] : (5+1)*second.low ≤ 2-second.σ)
    (sub_le_sub_left (strip left_end he n).2.1 _)

theorem left_residual (hc : c ∈ rangeC) (he : θ ∈ unit)
    (hn : 1 ≤ n) (ht : 2 ≤ n ∨ θ = 1) :
    0 < residual c second.low θ n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  apply high_residual hc left_end he
  apply (jump_over left_end he _).le
  by_cases hm : 1 ≤ m
  · exact start_low he hm
  rw [show m = 0 by omega,ht.resolve_left (by omega),full_t]
  norm_num [t,s,low,second]

namespace Cross

variable (H : Cross c d θ n)
include H

theorem bill : second.T d θ n - 5 = c * second.endRatio d θ n :=
  sub_eq_zero.mp H.root

theorem beyond : 5 < second.T d θ n :=
  sub_pos.mp (H.bill.symm ▸ mul_pos H.parameter.1 (rp H.rate H.first n))

theorem near : second.T d θ n < 201/40 :=
  lt_of_not_ge fun h => (high_residual H.parameter H.rate H.first h).ne H.root.symm

theorem hi : d < second.D := H.rate.2.lt_of_ne fun he => by
  have h := H.beyond
  rw [he,(stationary θ n).2] at h
  norm_num [second] at h

theorem lo (ht : 2 ≤ n ∨ θ = 1) : second.low < d := H.rate.1.lt_of_ne fun he => by
  have h := H.root
  rw [← he] at h
  exact (left_residual H.parameter H.first H.index ht).ne h.symm

end Cross

end Sumsets.Spectra.IntegerFamily
