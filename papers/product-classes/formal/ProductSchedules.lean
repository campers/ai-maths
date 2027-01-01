module

public import ProductMass

/-! Schedules for positive-dimensional fibres, and for dimension zero at either infinite endpoint. -/

public section
noncomputable section
open Set Filter
open scoped Topology
namespace Sumsets.MulGrid
open Sumsets.Sieve Sumsets.Node

open MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal MeasureTheory Pointwise
open Sumsets.Back

variable {r s d z a b : ℝ} {A B : Set ℝ}

theorem ordinary_schedule (hr : 2 ≤ r) (hs : r ≤ s) (he : s*d ≤ 2) :
    Suitable d (Exact r) (Exact s) := by
  intro z hp
  have hn : z ∉ Obstruction r s :=
    fun ho => (((product_criterion r hr).1 s hs).1.symm.subset (Or.inr ho)) hp
  refine ⟨fun _ => r,fun _ => s,⟨fun _ => hr,fun _ => hs,monotone_const,monotone_const,
    fun _ => hn⟩,fun _ => he,?_,?_⟩
  · rw [← finite_agreement hr]
    exact fun _ hh => hh.finite
  rw [← finite_agreement (hr.trans hs)]
  exact fun _ hh => hh.finite

theorem unbounded_schedule (ha : ExponentClass A) :
    Suitable 0 A {x | Liouville x} := by
  intro z hp
  have hu (a : ℝ) (h : 2 ≤ a) : Tendsto (fun n : ℕ => a+n) atTop atTop :=
    tendsto_atTop_mono (fun n => show (n:ℝ) ≤ a+n from le_add_of_nonneg_left
      (by linarith)) tendsto_natCast_atTop_atTop
  have hm (a : ℝ) : Monotone (fun n : ℕ => a+n) :=
    fun _ _ h => add_le_add le_rfl (Nat.cast_le.mpr h)
  rcases ha with ⟨r,hr,rfl⟩|rfl
  · have hn : z ∉ ObstructionInf r :=
      fun ho => ((product_criterion r hr).2.1.symm.subset (Or.inr ho)) hp
    refine ⟨fun _ => r,fun n => r+n,⟨fun _ => hr,fun n =>
      le_add_of_nonneg_right (Nat.cast_nonneg _),monotone_const,hm r,?_⟩,by simp,?_,
      fun _ hh => hh.infinite (hu r hr)⟩
    · rintro n ⟨t,K,ht,hk,_,hh⟩
      exact hn ⟨t,K,ht,hk,hh⟩
    rw [← finite_agreement hr]
    exact fun _ hh => hh.finite
  let s := fun n : ℕ => 2+(n:ℝ)
  refine ⟨s,s,⟨fun _ => le_add_of_nonneg_right (Nat.cast_nonneg _),fun _ => le_rfl,
    hm 2,hm 2,?_⟩,by simp,fun _ hh => hh.infinite (hu 2 le_rfl),
    fun _ hh => hh.infinite (hu 2 le_rfl)⟩
  rintro n ⟨t,K,ht,hk,h',_⟩
  unfold s at *
  nlinarith

theorem thick (h : Survives d A) : ThickCover A := by
  intro U hu
  by_contra! hh
  have hk (n : ℕ) : IsClosed (closure (U n)) ∧ volume (closure (U n)) = 0 :=
    ⟨isClosed_closure,le_antisymm (hh n) bot_le⟩
  have hi : (A \ ⋃ n, closure (U n)) ⊆ ⋃ _ : ℕ, (∅ : Set ℝ) := by
    rintro x ⟨hx,hn⟩
    obtain ⟨n,hx⟩ := mem_iUnion.mp (hu hx)
    exact (hn (mem_iUnion.mpr ⟨n,subset_closure hx⟩)).elim
  obtain ⟨_,hz⟩ := h _ hk _ hi
  simp at hz

end Sumsets.MulGrid
