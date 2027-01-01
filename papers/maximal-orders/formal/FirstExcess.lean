module

public import ThresholdSet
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

def must (i : Bool) (B : ℝ) := {u ∈ selection i B | rate i u < B}

theorem mem_must {u : Lot} {i : Bool} {B : ℝ} :
    u ∈ must i B ↔ eligible u ∧ rate i u < B := by
  rw [must,mem_filter,mem_selection]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.le⟩,h.2⟩⟩

theorem oversized {n : ℕ} (hn : 1 ≤ n) (i : Bool) :
    (n:ℝ) < outlay i (selection i (16*n)) := by
  let k := Nat.log 2 (4*n)
  let u : Lot := (2,k)
  have hu : eligible u := Nat.prime_two
  have h1 : 4*n < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
  have h2 : 2^(k+1) ≤ 8*n := by
    have ht : 2^k ≤ 4*n := Nat.pow_log_le_self 2 (by omega)
    rw [pow_succ]
    omega
  have hk : k ≠ 0 := by intro he; rw [he] at h1; norm_num at h1; omega
  have hl : 4*(n:ℝ) < (2:ℝ)^(k+1) := by exact_mod_cast h1
  have hh : (2:ℝ)^(k+1) ≤ 8*n := by exact_mod_cast h2
  obtain ⟨_,hb,hb'⟩ := fee_bounds (k := k) Nat.prime_two i
  rw [Nat.cast_ofNat] at hb hb'
  have hf : (n:ℝ) < fee i u := by
    change (n:ℝ) < fee i (2,k)
    rcases hb' with h|h
    · linarith
    exact False.elim (hk h.2)
  have hs : u ∈ selection i (16*n) := by
    refine mem_selection.mpr ⟨hu,(rate_iff hu).mpr ?_⟩
    have hg : 1/2 ≤ gain u := by
      change _ ≤ log ((2:ℕ):ℝ)
      rw [Nat.cast_ofNat]
      exact Sieve.log_two_bounds.1
    exact hb.trans (hh.trans (by nlinarith [mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α := ℝ) n)]))
  exact hf.trans_le (single_le_sum (f := fee i)
    (fun a ha => fee_nonneg (selection_valid _ _ a ha) i) hs)

structure Crossing (i : Bool) (n : ℕ) (B : ℝ) : Prop where
  up : B ≤ 16*n
  nonneg : 0 ≤ B
  under : outlay i (must i B) ≤ n
  over : (n:ℝ) < outlay i (selection i B)

theorem crossing {n : ℕ} (hn : 1 ≤ n) (i : Bool) : ∃ B, Crossing i n B := by
  let S := selection i (16*n)
  let T := {u ∈ S | (n:ℝ) < outlay i (selection i (rate i u))}
  have ne : S.Nonempty := by
    by_contra! h
    have h1 : (n:ℝ) < outlay i S := oversized hn i
    rw [h,outlay,sum_empty] at h1
    exact (Nat.cast_nonneg n).not_gt h1
  obtain ⟨u,hu,hm⟩ := exists_max_image S (rate i) ne
  have hh : S ⊆ selection i (rate i u) := fun v hv =>
    mem_selection.mpr ⟨selection_valid _ _ v hv,hm v hv⟩
  have ht : u ∈ T := mem_filter.mpr ⟨hu, (oversized hn i).trans_le
    (outlay_mono (selection_valid _ _) hh)⟩
  obtain ⟨v,hv,hmin⟩ := exists_min_image T (rate i) ⟨u,ht⟩
  obtain ⟨hv',ho⟩ := mem_filter.mp hv
  obtain ⟨hp,hb⟩ := mem_selection.mp hv'
  refine ⟨rate i v,hb,div_nonneg (fee_nonneg hp i) (gain_pos hp).le,?_,ho⟩
  by_contra! hx
  have hne : (must i (rate i v)).Nonempty := by
    by_contra! h
    rw [h,outlay,sum_empty] at hx
    exact (Nat.cast_nonneg n).not_gt hx
  obtain ⟨w,hw,hw'⟩ := exists_max_image _ (rate i) hne
  have hs : must i (rate i v) ⊆ selection i (rate i w) := fun a ha =>
    mem_selection.mpr ⟨(mem_must.mp ha).1,hw' a ha⟩
  obtain ⟨hpw,hlt⟩ := mem_must.mp hw
  have hwT : w ∈ T := mem_filter.mpr
    ⟨mem_selection.mpr ⟨hpw,hlt.le.trans hb⟩,
     hx.trans_le (outlay_mono (selection_valid _ _) hs)⟩
  exact (hmin w hwT).not_gt hlt

theorem eventually_cross (D : ℝ) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ (i : Bool) (B : ℝ), Crossing i n B → D < B := by
  filter_upwards [((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Filter.eventually_ge_atTop ((box D+1)^3)))] with n hn
  intro i B hb
  by_contra! he
  exact hb.over.not_ge ((outlay_mono (selection_valid _ D)
    (selection_mono i he)).trans ((total_le i D).trans hn))

end MaxOrder.Packing
