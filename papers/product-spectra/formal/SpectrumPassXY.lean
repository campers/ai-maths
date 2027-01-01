module

public import SpectrumPassDescent
public import SpectrumPassRun

/-! Exhibit the two trips terminating without the last z record. -/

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

theorem visit_x : Trip H.book d F.x := by
  let B := beginAt H.book (cut H.book F.x) 1
  have hf : B.floors H.book := by
    intro i hi
    have hu := H.cg
    rcases H.split hi with rfl|rfl|rfl <;> rcases H.family with rfl|rfl <;>
      norm_num [B,beginAt,cut,Data.M,first,second,y,book,row] at hu ⊢ <;> linarith only [hu]
  refine ⟨_,1,B,B,0,0,cut_pos H.hx H.px,cut_le H.hx,le_rfl,.nil _,rfl,hf,
    cut_eq H.hx,.nil _,hf,⟨F.x,H.hx,H.px,by simpa [B,beginAt] using Data.bound H.hx⟩,
    H.book.W,H.normal.1,?_⟩
  have h := (H.normal.1.2 _ H.hx H.px).2
  have hw : 0 < 1 + H.book.W := add_pos one_pos H.book.wp
  rw [value,le_div_iff₀ hw] at h
  have he : B.J = cost F.x (H.book.a F.x) H.book.W := by
    rcases H.family with rfl|rfl <;>
      norm_num [B,beginAt,cut,Data.M,Data.base,first,second,y,book,row,cost]
  rw [he,show B.p = 1 by rfl,mul_one]
  linarith only [h]

theorem right_budget (p : ℝ) : F.S d θ n*p = (2-d*(1+F.T d θ n))*p := by
  exact congrArg (fun w => w*p) (show F.S d θ n = 2-d*(1+F.T d θ n) by linarith only [H.charge H.index])

theorem visit_y : Trip H.book d F.y := by
  have h₀ := Nat.zero_le n
  refine ⟨_,_,_,_,_,_,cut_pos H.hy H.py,H.starts,le_rfl,H.start_chain H.cut_edge,
    by simp [here,Q],H.floor h₀,?_,H.run le_rfl H.cut_edge,H.floor le_rfl,
    ⟨F.z,H.hz,H.pz,?_⟩,F.T d θ n,H.final_permit,(H.right_budget _).le⟩
  · rw [y_at,H.ay,midHeight]
  rw [H.az]
  refine (H.covered le_rfl).trans ?_
  rw [← H.mid_scale]
  exact mul_le_of_le_one_right (Data.mp H.hz).le (cut_le H.hy)

end Drive
end Sumsets.Spectra.Three
