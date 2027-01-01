module

public import SpectrumBandQuestion
public import SpectrumTest

/-! Equation (4) on the three-argument section, with c positive. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Bands
open Sumsets.Spectra.Many

variable {c t u w : ℝ}


structure Family where
  c : ℝ
  pos : 0 < c
  cap : c ≤ 4/5

namespace Family
variable (F : Family)

@[expose] def row (u : ℝ) := if u = 1 then (2:ℝ)/3 else if u = 3 then F.c/2 else F.c/3

@[expose] def data : Data where
  W := 6
  I := {1,3,4}
  a := F.row
  x := 1
  finite := by simp
  first := by
    refine ⟨by simp,le_rfl,by norm_num,by norm_num [row],?_⟩
    intro i hi
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hi
    rcases hi with rfl|rfl|rfl <;> norm_num
  cap := by
    intro i hi
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hi
    rcases hi with rfl|rfl|rfl <;> norm_num [row] <;> constructor <;> linarith [F.pos,F.cap]
  pair := by
    intro i hi j hj h
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hi hj
    rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
      norm_num [row] at * <;> constructor <;> linarith [F.pos,F.cap]

theorem set_eq : F.data.E = triple F.c := by
  ext z
  norm_num [Data.E,data,row,levels,triple]

theorem lambda : F.data.growth = 3 := by norm_num [Data.growth,data,row]
theorem init : F.data.base = 10/13 := by norm_num [Data.base,cost,data,row]
theorem first_cut : cut F.data 1 = 4/5 := by norm_num [cut,Data.M,data,row]
theorem mid_cut : cut F.data 3 = F.c := by
  norm_num [cut,Data.M,data,row]; ring
theorem end_cut : cut F.data 4 = F.c := by
  norm_num [cut,Data.M,data,row]; ring

end Family

theorem pairs_iff (hc : 0 < c) : pairs c ↔ c ≤ 4/5 := by
  norm_num [pairs,pair_test 6 1 3 _ _ (by norm_num) (by norm_num) (by norm_num),
    pair_test 6 1 4 _ _ (by norm_num) (by norm_num) (by norm_num),
    pair_test 6 3 4 _ _ (by norm_num) (by norm_num) (by norm_num)]
  constructor
  · intro h
    linarith
  intro h
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,?_,?_,?_,?_,?_⟩ <;> linarith

theorem valid (h : (triple c).Nonempty) : c ≤ 4/5 := by
  obtain ⟨z,hz,h₁,h₃,_⟩ := h
  have hh : (two 6 1 3 (2/3) (c/2)).Nonempty := ⟨z,by norm_num;exact hz,h₁,h₃⟩
  norm_num [pair_test 6 1 3 _ _ (by norm_num) (by norm_num) (by norm_num)] at hh
  linarith

end Sumsets.Spectra.Bands
