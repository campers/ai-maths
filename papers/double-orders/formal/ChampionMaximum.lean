module

public import DoubleChoice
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

theorem selected_balance {B : ℝ} (hb : 0 < B) (i : Bool) :
    balance i B (selection i B) =
      log (champion i B) - expense i (champion i B) / B := by
  have hs := selection_valid i B
  have hh := (encoded_expense hs i)
  apply le_antisymm
  · rw [balance_eq,profit_log hs]
    exact sub_le_sub_left (div_le_div_of_nonneg_right hh hb.le) _
  have h := balance_max i hb (initial_valid (champion i B))
  rwa [balance_eq,initial_profit (champion_pos ..),initial_outlay] at h

theorem champion_best {B : ℝ} (hb : 0 < B) (i : Bool) {m : ℕ} (hm : 0 < m) :
    expense i (champion i B) - B * log (champion i B) ≤ expense i m - B * log m := by
  have h := balance_max i hb (initial_valid m)
  rw [selected_balance hb,balance_eq,initial_profit hm,initial_outlay] at h
  field_simp at h
  linarith

theorem champion_largest {B : ℝ} (hb : 0 < B) (i : Bool) {m : ℕ} (hm : 0 < m)
    (he : expense i m - B * log m ≤ expense i (champion i B) - B * log (champion i B)) :
    m ≤ champion i B := by
  have h : balance i B (selection i B) ≤ balance i B (initial m) := by
    rw [selected_balance hb,balance_eq,initial_profit hm,initial_outlay]
    field_simp
    linarith
  have sub : initial m ⊆ selection i B := by
    intro u hu
    have hp := initial_valid m u hu
    refine mem_selection.mpr ⟨hp,(margin_nonneg hb hp).mp ?_⟩
    have hf : valid ((initial m).erase u) :=
      fun v hv => initial_valid m v (mem_erase.mp hv).2
    have hr := (balance_max i hb hf).trans h
    unfold balance at hr
    linarith [sum_erase_add (initial m) (margin i B) hu]
  have hh : profit (initial m) ≤ profit (selection i B) :=
    sum_le_sum_of_subset_of_nonneg sub
      (fun u hu _ => (gain_pos (selection_valid _ _ u hu)).le)
  rw [initial_profit hm,profit_log (selection_valid i B)] at hh
  have h1 := champion_pos i B
  change log m ≤ log (champion i B) at hh
  exact_mod_cast (log_le_log_iff (by exact_mod_cast hm) (by exact_mod_cast h1)).mp hh

theorem champion_record {B : ℝ} (hb : 0 < B) (i : Bool) {m : ℕ} (hm : 0 < m)
    (hc : expense i m ≤ expense i (champion i B)) : m ≤ champion i B := by
  have h := champion_best hb i hm
  have h1 := champion_pos i B
  have ht : log m ≤ log (champion i B) := le_of_mul_le_mul_left (by linarith) hb
  exact_mod_cast (log_le_log_iff (by exact_mod_cast hm) (by exact_mod_cast h1)).mp ht

theorem champion_large (i : Bool) (M : ℕ) : ∃ R : ℝ, ∀ B > R, M < champion i B := by
  obtain ⟨p,hp,h⟩ := Nat.exists_infinite_primes (M+1)
  refine ⟨rate i (p,0), fun B hB => ?_⟩
  have hh : (p,0) ∈ selection i B := mem_selection.mpr ⟨h,hB.le⟩
  exact lt_of_lt_of_le hp (Nat.le_of_dvd (champion_pos i B)
    (dvd_prod_of_mem Prod.fst hh))

end MaxOrder.Doubles
