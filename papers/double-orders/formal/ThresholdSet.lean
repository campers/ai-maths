module

public import OrderCosts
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

theorem fee_nonneg {u : Lot} (hu : eligible u) (i : Bool) : 0 ≤ fee i u :=
  (fee_bounds (k := u.2) hu i).1

theorem power_lot {u : Lot} (hu : eligible u) :
    u.1 ≤ u.1^(u.2+1) ∧ u.2 ≤ u.1^(u.2+1) := by
  refine ⟨Nat.le_self_pow (by omega) _, ?_⟩
  exact (Nat.le_succ _).trans (Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_left hu.two_le (u.2+1)))

theorem rate_iff {u : Lot} {i : Bool} {B : ℝ} (hu : eligible u) :
    rate i u ≤ B ↔ fee i u ≤ B * gain u := div_le_iff₀ (gain_pos hu)

def box (B : ℝ) := 64*(B^2+1)
def slots (T : ℝ) : Finset Lot := Iic ⌊T⌋₊ ×ˢ Iic ⌊T⌋₊

theorem mem_slots {u : Lot} {T : ℝ} (hu : eligible u)
    (ht : (u.1:ℝ)^(u.2+1) ≤ T) : u ∈ slots T := by
  have h : u.1^(u.2+1) ≤ ⌊T⌋₊ := Nat.le_floor (by rwa [Nat.cast_pow])
  have hl := power_lot hu
  exact mem_product.mpr ⟨mem_Iic.mpr (hl.1.trans h),mem_Iic.mpr (hl.2.trans h)⟩

theorem rate_power {i : Bool} {B : ℝ} {u : Lot} (hu : eligible u) (h : rate i u ≤ B) :
    (u.1:ℝ)^(u.2+1) ≤ box B := by
  have hf := (fee_bounds (k := u.2) hu i).2.2
  have h2 : (u.1:ℝ) ≤ (u.1:ℝ)^(u.2+1) := by exact_mod_cast (power_lot hu).1
  have hp := cast_ge hu
  have hh : gain u ^ 2 ≤ 2 * (u.1:ℝ) := by
    have he := pow_div_factorial_le_exp (gain u) (gain_pos hu).le 2
    rw [gain,exp_log (by linarith)] at he
    norm_num [gain,Nat.factorial] at he ⊢
    linarith
  rcases hf with ht|⟨hp',hk⟩
  · have ht' : (u.1:ℝ)^(u.2+1) ≤ 4*(B*gain u) :=
      ht.trans (by gcongr; exact (rate_iff hu).mp h)
    have hq := pow_le_pow_left₀ (by positivity) ht' 2
    have h3 : (u.1:ℝ)^(u.2+1) * (u.1:ℝ)^(u.2+1) ≤
        32*B^2 * (u.1:ℝ)^(u.2+1) := by
      have h4 : gain u ^ 2 ≤ 2 * (u.1:ℝ)^(u.2+1) := by linarith
      linarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg B)]
    have h5 := le_of_mul_le_mul_right h3 (by linarith)
    unfold box
    nlinarith
  rw [hp',hk]
  unfold box
  norm_num
  nlinarith

def selection (i : Bool) (B : ℝ) :=
  {u ∈ slots (box B) | u.1.Prime ∧ rate i u ≤ B}

theorem mem_selection {u : Lot} {i : Bool} {B : ℝ} :
    u ∈ selection i B ↔ eligible u ∧ rate i u ≤ B := by
  rw [selection,mem_filter]
  exact ⟨And.right,fun h => ⟨mem_slots h.1 (rate_power h.1 h.2),h⟩⟩

theorem selection_valid (i : Bool) (B : ℝ) : valid (selection i B) :=
  fun _ hu => (mem_selection.mp hu).1

theorem outlay_mono {i : Bool} {S T : Finset Lot} (ht : valid T) (h : S ⊆ T) :
    outlay i S ≤ outlay i T :=
  sum_le_sum_of_subset_of_nonneg h (fun u hu _ => fee_nonneg (ht u hu) i)

theorem selection_mono {a b : ℝ} (i : Bool) (h : a ≤ b) : selection i a ⊆ selection i b := by
  intro u hu
  exact mem_selection.mpr ⟨(mem_selection.mp hu).1,(mem_selection.mp hu).2.trans h⟩

theorem total_le (i : Bool) (B : ℝ) :
    outlay i (selection i B) ≤ (box B+1)^3 := by
  have hb : 0 ≤ box B := by unfold box; positivity
  have hc : ((selection i B).card:ℝ) ≤ (box B+1)^2 := by
    have h : (selection i B).card ≤ (slots (box B)).card :=
      card_le_card (filter_subset _ _)
    rw [slots,card_product,Nat.card_Iic] at h
    refine (Nat.cast_le (α := ℝ) |>.mpr h).trans ?_
    push_cast
    rw [sq]
    gcongr <;> exact Nat.floor_le hb
  have hf : 0 ≤ box B + 1 := by positivity
  calc
    _ ≤ ∑ _u ∈ selection i B, (box B+1) := by
      apply sum_le_sum
      intro u hu
      obtain ⟨hp,hr⟩ := mem_selection.mp hu
      exact (fee_bounds (k := u.2) hp i).2.1.trans
        ((rate_power hp hr).trans (by linarith))
    _ = ((selection i B).card:ℝ)*(box B+1) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := by rw [pow_succ]; gcongr

end MaxOrder.Packing
