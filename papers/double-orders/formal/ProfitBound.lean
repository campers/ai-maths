module

public import FirstExcess
public import Mathlib.Algebra.BigOperators.Field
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

def choices (i : Bool) (n : ℕ) : Set ℝ :=
  {v | ∃ S, valid S ∧ outlay i S ≤ n ∧ profit S = v}

def optimum (i : Bool) (n : ℕ) := sSup (choices i n)

def margin (i : Bool) (B : ℝ) (u : Lot) := gain u - fee i u / B

def balance (i : Bool) (B : ℝ) (S : Finset Lot) := ∑ u ∈ S, margin i B u

def dual (i : Bool) (n : ℕ) (B : ℝ) :=
  (n:ℝ)/B + balance i B (selection i B)

theorem balance_eq (i : Bool) (B : ℝ) (S : Finset Lot) :
    balance i B S = profit S - outlay i S / B := by
  simp only [balance,margin,profit,outlay,sum_sub_distrib,sum_div]

theorem margin_nonneg {i : Bool} {B : ℝ} (hb : 0 < B) {u : Lot} (hu : eligible u) :
    0 ≤ margin i B u ↔ rate i u ≤ B := by
  rw [margin,sub_nonneg,div_le_iff₀ hb,mul_comm,rate_iff hu]

theorem margin_pos {i : Bool} {B : ℝ} (hb : 0 < B) {u : Lot} (hu : eligible u) :
    0 < margin i B u ↔ rate i u < B := by
  rw [margin,sub_pos,div_lt_iff₀ hb,mul_comm,rate,div_lt_iff₀ (gain_pos hu)]

theorem best_balance {S T : Finset Lot} {B : ℝ} {i : Bool} (hb : 0 < B)
    (hS : valid S) (hin : must i B ⊆ T) (hout : T ⊆ selection i B) :
    balance i B S ≤ balance i B T := by
  calc
    _ ≤ balance i B (S ∩ T) := by
      have ht : S ∩ T ⊆ S := inter_subset_left
      have hh : ∑ u ∈ S \ (S ∩ T), margin i B u ≤ 0 := by
        apply sum_nonpos
        intro u hu
        obtain ⟨h,hh⟩ := mem_sdiff.mp hu
        by_contra! he
        exact hh (mem_inter.mpr ⟨h,hin (mem_must.mpr
          ⟨hS u h,(margin_pos hb (hS u h)).mp he⟩)⟩)
      unfold balance
      linarith [sum_sdiff (f := margin i B) ht]
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg inter_subset_right
      intro u hu _
      obtain ⟨h,hh⟩ := mem_selection.mp (hout hu)
      exact (margin_nonneg hb h).mpr hh

theorem balance_max {S : Finset Lot} {B : ℝ} (i : Bool) (hb : 0 < B)
    (hS : valid S) : balance i B S ≤ balance i B (selection i B) :=
  best_balance hb hS (filter_subset _ _) (Subset.refl _)

theorem dual_upper {i : Bool} {n : ℕ} {B : ℝ} (hb : 0 < B) :
    ∀ v ∈ choices i n, v ≤ dual i n B := by
  rintro v ⟨S,hs,hk,rfl⟩
  have hh := balance_max i hb hs
  rw [balance_eq] at hh
  unfold dual
  linarith [div_le_div_of_nonneg_right hk hb.le]

theorem opt_le_dual {B : ℝ} (hb : 0 < B) (i : Bool) (n : ℕ) :
    optimum i n ≤ dual i n B := by
  apply csSup_le _ (dual_upper hb)
  refine ⟨profit ∅,∅,?_,?_,rfl⟩
  · simp [valid]
  · simp [outlay]

theorem le_opt {i : Bool} {n : ℕ} {S : Finset Lot} (hs : valid S)
    (hk : outlay i S ≤ n) : profit S ≤ optimum i n :=
  le_csSup (show BddAbove (choices i n) from
    ⟨dual i n 1,fun _ hh => dual_upper zero_lt_one _ hh⟩) (show profit S ∈ choices i n from
      ⟨S,hs,hk,rfl⟩)

theorem crossing_subset {i : Bool} {n : ℕ} {B : ℝ} (h : Crossing i n B) :
    ∃ S, must i B ⊆ S ∧ S ⊆ selection i B ∧ outlay i S ≤ n ∧
      ∃ u ∈ selection i B, (n:ℝ) < outlay i S + fee i u := by
  let A := {T ∈ (selection i B).powerset | must i B ⊆ T ∧ outlay i T ≤ n}
  have hne : A.Nonempty := ⟨must i B,mem_filter.mpr
    ⟨mem_powerset.mpr (filter_subset _ _), Subset.refl _,h.under⟩⟩
  obtain ⟨S,hS,hmax⟩ := exists_max_image A card hne
  obtain ⟨hh,hin,hl⟩ := mem_filter.mp hS
  have hout := mem_powerset.mp hh
  refine ⟨S,hin,hout,hl,?_⟩
  have hu : ¬ selection i B ⊆ S := by
    intro he
    exact h.over.not_ge ((outlay_mono (fun u hu => selection_valid i B u (hout hu)) he).trans hl)
  obtain ⟨u,hu,hu'⟩ := not_subset.mp hu
  refine ⟨u,hu,?_⟩
  by_contra! hx
  have ht : insert u S ∈ A := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hu hout),
      hin.trans (subset_insert _ _),?_⟩
    rw [outlay,sum_insert hu',add_comm]
    exact hx
  have hc := hmax _ ht
  rw [card_insert_of_notMem hu'] at hc
  omega

end MaxOrder.Packing
