module

public import SpectrumCycle

/-! The exact lower bound at two cutoffs, with non-σ-finiteness at 23/99. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
open Sumsets.MulGrid
namespace Sumsets.Spectra.Example

variable {s t u : ℝ} {n : ℕ}

theorem high : High jump 4 := by
  refine ⟨fun b hb => Eventually.of_forall fun n => (jump_mem n).2.trans hb.le,?_⟩
  exact fun b hb => four.mono fun n hn => hn.symm ▸ hb

theorem first : Scores jump span (fun _ => 3/7) 2 ∧ Low (fun _ => (3:ℝ)/7) (3/7) := by
  refine ⟨⟨by norm_num,?_⟩,fun b hb => Eventually.of_forall fun _ => hb.le,
    fun b hb => (Eventually.of_forall fun _ => hb).frequently⟩
  intro n
  rw [max_eq_right (by linarith only [(jump_mem n).1] : 3/7 ≤ jump n-2),span,length]
  ring

@[expose] def second : ℕ → ℝ
  | 0 => 1/6
  | n+1 => (jump n-3)/span n

theorem second_range (n : ℕ) : second n ∈ Icc (1/6:ℝ) (3/14) := by
  cases n with
  | zero => norm_num [second]
  | succ n =>
    rw [second,mem_Icc,le_div_iff₀ (range_bounds.pos _),div_le_iff₀ (range_bounds.pos _),
      span,length]
    constructor <;> linarith only [(jump_mem n).1,(jump_mem n).2]

theorem scores : Scores jump span second 3 := by
  refine ⟨by norm_num [second],?_⟩
  intro n
  rw [second,div_mul_cancel₀ _ (range_bounds.pos n).ne',max_eq_right]
  linarith only [(second_range n).2,(jump_mem n).1]

theorem low : Low second (1/6) := by
  refine ⟨fun b hb => Eventually.of_forall fun n => hb.le.trans (second_range n).1,?_⟩
  intro b hb
  apply frequently_atTop.mpr
  intro k
  obtain ⟨n,h₁,h₂,h₃⟩ := (returns.and_eventually
    ((vanishes.eventually (eventually_lt_nhds (sub_pos.mpr hb))).and (eventually_ge_atTop k))).exists
  refine ⟨n+1,by omega,?_⟩
  have he : jump n = 40/11+tol n := by rw [jump,select,ite_eq_left h₁]
  rw [second,div_lt_iff₀ (range_bounds.pos _),span,length,he]
  nlinarith only [h₂,hb,mul_pos (sub_pos.mpr hb) (tol_mem n).1]

theorem local_joint (v w : ℝ) (hv : v < w) :
    LargeAt (23/99) (two 4 2 3 (3/7) (1/6) ∩ Ioo v w) := by
  let a (x : ℝ) := if x = 2 then (3:ℝ)/7 else 1/6
  have hp : Prescribe 4 {2,3} a jump span := by
    refine ⟨by norm_num,high,?_⟩
    intro x hx
    simp only [mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with rfl|rfl
    · exact ⟨by norm_num,_,first.1,by simpa [a] using first.2⟩
    exact ⟨by norm_num,_,scores,by simpa [a] using low⟩
  apply large_mono (local_large range_bounds costs hp (by norm_num : (0:ℝ) < 23/99)
    (Eventually.of_forall safe) hv)
  rintro z ⟨⟨hz,hx⟩,hh⟩
  exact ⟨⟨hz,by simpa [a] using hx 2 (by simp),by simpa [a] using hx 3 (by simp)⟩,hh⟩

theorem joint_large : LargeAt (23/99) (two 4 2 3 (3/7) (1/6)) :=
  large_mono (local_joint 0 1 zero_lt_one) inter_subset_left

theorem joint_lower : ENNReal.ofReal (23/99) ≤ dimH (two 4 2 3 (3/7) (1/6)) :=
  large_dim (by norm_num) joint_large

end Sumsets.Spectra.Example
