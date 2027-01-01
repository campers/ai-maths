module

public import LogTwo
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Basic.Real.Basic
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

/-!
The two arithmetic maximization problems. The index (p,k) increases
the exponent of p from k to k+1. False denotes the permutation cost,
true the integral-matrix cost, including a free first factor 2.
-/

abbrev Lot := ℕ × ℕ
def column (p k : ℕ) := ({p} : Finset ℕ) ×ˢ range k

def charge (i : Bool) (p k : ℕ) : ℝ :=
  if k = 0 ∨ (i = true ∧ p = 2 ∧ k = 1) then 0
  else (p:ℝ)^k * (if i then 1-1/(p:ℝ) else 1)

def fee (i : Bool) (u : Lot) := charge i u.1 (u.2+1) - charge i u.1 u.2
def gain (u : Lot) := log u.1
def saved (u : Lot) := fee false u - fee true u
def eligible (u : Lot) := u.1.Prime
def valid (S : Finset Lot) := ∀ u ∈ S, eligible u
def outlay (i : Bool) (S : Finset Lot) := ∑ u ∈ S, fee i u
def profit (S : Finset Lot) := ∑ u ∈ S, gain u
def rate (i : Bool) (u : Lot) := fee i u / gain u
def mult (i : Bool) : ℕ := if i then 2 else 1

theorem cast_ge {p : ℕ} (hp : p.Prime) : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
theorem gain_pos {u : Lot} (hu : eligible u) : 0 < gain u :=
  log_pos (by exact_mod_cast hu.one_lt)

theorem coeff {p : ℕ} (hp : p.Prime) (i : Bool) :
    1/4 ≤ (1-1/(p:ℝ))^mult i ∧ (1-1/(p:ℝ))^mult i ≤ 1 := by
  have hp' := cast_ge hp
  have h : 0 < (p:ℝ) := by linarith
  have hu : 1/(p:ℝ) ≤ 1/2 := by gcongr
  have h0 : 0 < 1/(p:ℝ) := by positivity
  cases i <;> simp only [mult, Bool.false_eq_true, ite_true, ite_false, pow_one] <;> constructor <;> nlinarith

theorem fee_high {p k : ℕ} (hp : p.Prime) (i : Bool) (hk : 1 ≤ k)
    (he : ¬ (i = true ∧ p = 2 ∧ k = 1)) :
    fee i (p,k) = (p:ℝ)^(k+1) * (1-1/(p:ℝ))^mult i := by
  have h : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hn : k ≠ 0 := by omega
  have hn' : k+1 ≠ 1 := by omega
  simp only [fee,charge, Nat.succ_ne_zero,hn',and_false,or_self,ite_false,hn,he]
  rw [pow_succ]
  cases i <;> norm_num [mult] <;> field_simp

theorem fee_first {p : ℕ} (hp : p.Prime) :
    fee false (p,0) = p ∧
    fee true (p,0) = (if p = 2 then 0 else (p:ℝ)-1) := by
  have h : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  by_cases he : p = 2
  · subst p; norm_num [fee,charge]
  simp [fee,charge,he]
  field_simp

theorem fee_at_two (i : Bool) : fee i (2,1) = 2 := by
  cases i <;> norm_num [fee,charge]

theorem fee_bounds {p k : ℕ} (hp : p.Prime) (i : Bool) :
    0 ≤ fee i (p,k) ∧ fee i (p,k) ≤ (p:ℝ)^(k+1) ∧
    ((p:ℝ)^(k+1) ≤ 4 * fee i (p,k) ∨ (p = 2 ∧ k = 0)) := by
  rcases Nat.eq_zero_or_pos k with h|h
  · subst k
    have hh := cast_ge hp
    cases i
    · rw [(fee_first hp).1,pow_one]; exact ⟨by linarith, le_rfl, .inl (by linarith)⟩
    rw [(fee_first hp).2,pow_one]
    split
    · exact ⟨by norm_num, by linarith, .inr ⟨by assumption,rfl⟩⟩
    exact ⟨by linarith, by linarith, .inl (by linarith)⟩
  by_cases he : i = true ∧ p = 2 ∧ k = 1
  · obtain ⟨_,rfl,rfl⟩ := he
    norm_num [fee_at_two]
  rw [fee_high hp i h he]
  have h1 := mul_le_mul_of_nonneg_left (coeff hp i).1
    (show 0 ≤ (p:ℝ)^(k+1) by positivity)
  have h2 := mul_le_mul_of_nonneg_left (coeff hp i).2
    (show 0 ≤ (p:ℝ)^(k+1) by positivity)
  exact ⟨by linarith [show 0 ≤ (p:ℝ)^(k+1) by positivity],
    by linarith, .inl (by linarith)⟩

theorem saved_nonneg {u : Lot} (hu : eligible u) : 0 ≤ saved u := by
  obtain ⟨p,k⟩ := u
  change p.Prime at hu
  rw [saved,sub_nonneg]
  rcases Nat.eq_zero_or_pos k with h|h
  · subst k
    rw [(fee_first hu).1,(fee_first hu).2]
    split <;> linarith [cast_ge hu]
  by_cases he : true = true ∧ p = 2 ∧ k = 1
  · obtain ⟨_,rfl,rfl⟩ := he
    rw [fee_at_two,fee_at_two]
  rw [fee_high hu true h he,fee_high hu false h (by simp)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h0 := cast_ge hu
  have h1 : 0 < (p:ℝ) := by linarith
  have h2 : 1/(p:ℝ) ≤ 1/2 := by gcongr
  norm_num [mult]
  rw [one_div (p:ℝ)] at h2
  nlinarith [show 0 < (p:ℝ)⁻¹ by positivity]

theorem run_cost (p k : ℕ) (i : Bool) :
    ∑ j ∈ range k, fee i (p,j) = charge i p k := by
  change ∑ j ∈ range k, (charge i p (j+1) - charge i p j) = _
  rw [sum_range_sub]
  simp [charge]

theorem run_saved {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (he : p = 2 → 2 ≤ k) :
    ∑ j ∈ range k, saved (p,j) = (p:ℝ)^(k-1) := by
  simp only [saved,sum_sub_distrib,run_cost]
  have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hx : ¬(p = 2 ∧ k = 1) := by omega
  have hn : k ≠ 0 := by omega
  simp [charge,hx,hn]
  rw [show (p:ℝ)^k = (p:ℝ)^(k-1)*p by rw [← pow_succ, Nat.sub_add_cancel hk]]
  field_simp
  ring

end MaxOrder.Packing
