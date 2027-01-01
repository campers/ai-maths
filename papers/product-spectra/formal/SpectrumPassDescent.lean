module

public import SpectrumPassStart

/-! Explicit descent from the maximal jump to the visit at y. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Three
open Sumsets.Spectra.Many Family

variable {F : Family} {d c θ : ℝ} {n k : ℕ}

namespace Drive

variable (H : Drive F d c θ n)
include H

theorem start_step {r : ℝ} (hr : r ≤ F.edge) :
    Step H.book d r (beginAt H.book (cut H.book F.y) F.prior) F.middle := by
  have h := H.hi
  have h' := H.cg
  unfold Family.D at h
  refine ⟨F.edge,?_,hr,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    rcases H.family with rfl|rfl <;>
      norm_num [first,second,Data.M,cut,Data.base,Data.growth,book,row,y,
        pre,prior,edge,intermediate,middle,level,Entry.floors,beginAt,cost,max_def] at h h' ⊢ <;>
      linarith only [h,h']

theorem end_step {r : ℝ} (hr : r ≤ F.edge) :
    Step H.book d r F.middle (F.here d θ 0) := by
  have h := H.hi
  have h' := H.cg
  unfold Family.D at h
  refine ⟨F.x*F.pre+F.a,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    rcases H.family with rfl|rfl <;>
      norm_num [first,second,Data.growth,book,row,y,pre,prior,edge,intermediate,
        middle,level,Entry.floors,here,Q,S,midHeight,max_def] at h h' hr ⊢ <;>
      linarith only [h,h',hr]

theorem start_chain {r : ℝ} (hr : r ≤ F.edge) :
    Chain H.book d r 2 (beginAt H.book (cut H.book F.y) F.prior) (F.here d θ 0) :=
  ((Chain.nil _).snoc (H.start_step hr)).snoc (H.end_step hr)

end Drive
end Sumsets.Spectra.Three
