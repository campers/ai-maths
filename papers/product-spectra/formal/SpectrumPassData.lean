module

public import SpectrumPassGrowth
public import SpectrumTest

/-! Both tables obey (4) throughout the window of Lemma 7. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Three
open Sumsets.Spectra.Many Family

variable {F : Family} {d c θ : ℝ} {n k : ℕ}

namespace Drive

variable (H : Drive F d c θ n)

@[expose] def row (F : Family) (c i : ℝ) := if i = F.x then F.a else if i = F.y then F.b else c

@[expose] def book : Data where
  W := F.W
  I := {F.x, F.y, F.z}
  a := row F c
  x := F.x
  finite := by simp
  first := by
    refine ⟨by simp,H.xp,?_,by simpa [row] using H.ap,?_⟩
    · rcases H.family with rfl|rfl <;> norm_num [first,second]
    intro i hi
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hi
    rcases hi with rfl|rfl|rfl <;> rcases H.family with rfl|rfl <;> norm_num [first,second,y]
  cap := by
    intro i hi
    have hp := H.cp
    have hc := H.cg
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hi
    rcases hi with rfl|rfl|rfl <;> rcases H.family with rfl|rfl <;>
      norm_num [row,first,second,y] at hc ⊢ <;> constructor <;> linarith only [hp,hc]
  pair := by
    intro i hi j hj h
    have hp := H.cp
    have hc := H.cg
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hi hj
    rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;> rcases H.family with rfl|rfl <;>
      norm_num [row,first,second,y] at * <;> constructor <;> linarith only [hp,hc]

theorem eq_set : H.book.E = F.E c := by
  ext v
  rcases H.family with rfl|rfl <;> norm_num [Data.E,book,levels,Family.E,first,second,row,y]

theorem hx : F.x ∈ H.book.I := by simp [book]
theorem hy : F.y ∈ H.book.I := by simp [book]
theorem hz : F.z ∈ H.book.I := by simp [book]
theorem ax : H.book.a F.x = F.a := by simp [book,row]
theorem ay : H.book.a F.y = F.b := by
  rcases H.family with rfl|rfl <;> norm_num [first,second,y,book,row]
theorem az : H.book.a F.z = c := by
  rcases H.family with rfl|rfl <;> norm_num [first,second,y,book,row]
theorem px : 0 < H.book.a F.x := H.ax.symm ▸ H.ap
theorem py : 0 < H.book.a F.y := H.ay.symm ▸ H.bp
theorem pz : 0 < H.book.a F.z := H.az.symm ▸ H.cp

theorem grows : H.book.growth = F.y := by
  rcases H.family with rfl|rfl <;> norm_num [first,second,y,book,row,Data.growth]

theorem split {i : ℝ} (hi : i ∈ H.book.I) : i = F.x ∨ i = F.y ∨ i = F.z := by
  simpa [book] using hi

theorem pos {i : ℝ} (hi : i ∈ H.book.I) : 0 < H.book.a i := by
  rcases H.split hi with rfl|rfl|rfl
  · exact H.px
  · exact H.py
  · exact H.pz

theorem mid_scale : H.book.M F.z * cut H.book F.y = F.g := by
  rcases H.family with rfl|rfl <;> norm_num [Data.M,cut,book,first,second,y,row]

end Drive
end Sumsets.Spectra.Three
