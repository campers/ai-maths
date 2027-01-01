module

public import SpectrumPassPermit
public import SpectrumPassScale

/-! The two initial descent steps fit the cut for either positive minimum. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Three
open Sumsets.Spectra.Many Family

variable {F : Family} {d c θ : ℝ} {n k : ℕ}


namespace Family

@[expose] def pre (F : Family) := F.a-F.b
@[expose] def prior (F : Family) := F.a*F.pre-F.b
@[expose] def edge (F : Family) := F.x*F.prior+F.a*F.pre

@[expose] def intermediate (F : Family) : ℝ := if F.x = 1 then 23/28 else 239/308

/-- From the penultimate record through the step right before z changes. -/
@[expose] def level (F : Family) (p J : ℝ) : Entry :=
  ⟨p, J, fun i => if i = F.x then F.a*p else if i = F.y then F.b else F.g⟩

@[expose] def middle (F : Family) := F.level F.pre (F.pre*F.intermediate)

@[expose] def midHeight (F : Family) (d θ : ℝ) : ℕ → ℝ
  | 0 => F.b
  | j+1 => max (midHeight F d θ j) (F.T d θ j*F.Q d θ j-F.y*F.Q d θ j)

@[expose] def here (F : Family) (d θ : ℝ) (j : ℕ) : Entry :=
  let p := F.Q d θ j
  ⟨p, F.S d θ j*p, fun i => if i = F.x then F.a*p else if i = F.y then F.midHeight d θ j else F.g⟩

end Family

namespace Drive
variable (H : Drive F d c θ n)
include H

theorem cut_edge : cut H.book F.y ≤ F.edge := by
  rcases H.family with rfl|rfl <;>
    norm_num [cut,Data.M,book,row,y,edge,pre,prior,first,second]

theorem edge_low : F.edge ≤ F.y := by
  rcases H.family with rfl|rfl <;> norm_num [y,edge,pre,prior,first,second]

theorem starts : cut H.book F.y ≤ F.prior := by
  rcases H.family with rfl|rfl <;> norm_num [cut,Data.M,book,row,y,pre,prior,first,second]

theorem length_limit : F.endRatio d θ n * cut H.book F.y ≤ F.edge := by
  have h := H.charge H.index
  have h' := mul_le_mul_of_nonneg_left H.within H.dp.le
  have hh := H.hi
  unfold Family.D at hh
  have hk := H.within
  have he : F.S d θ n * cut H.book F.y + (F.T d θ n-1)*cut H.book F.y ≤ F.edge * F.S d θ n := by
    rcases H.family with rfl|rfl <;>
      norm_num [cut,Data.M,book,row,y,edge,pre,prior,first,second] at h h' hh hk ⊢ <;>
      linarith only [h,h',hh,hk]
  apply le_of_mul_le_mul_right _ (H.sp n)
  linarith only [he,congrArg (fun w => w*cut H.book F.y) H.last_cost]

end Drive
end Sumsets.Spectra.Three
