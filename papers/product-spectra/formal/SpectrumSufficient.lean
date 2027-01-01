module

public import SpectrumSchedule

/-! Every accepted test gives the requested dimension bound in every nonempty interval, including d = 0. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Many

variable {D : Data} {i j d t v w l u : ℝ} {s q r : State}

namespace Flow
open Data Relation

open Sumsets.MulGrid

theorem model (B : Budget D d v) :
    ∃ T L S, RangeBounds T L D.growth ((D.W-D.x)/D.a D.x) ∧ Costs T L S ∧
      Prescribe D.W D.I D.a T L ∧ ∀ n, d-v ≤ rate T S n := by
  obtain ⟨g,h,hT,hU⟩ := schedule B
  let T (n : ℕ) := (g (n+1)).T
  let L (n : ℕ) := (g (n+1)).L
  let S (n : ℕ) := (g n).S
  have hr : RangeBounds T L D.growth ((D.W-D.x)/D.a D.x) :=
    ⟨D.gt,fun n => ⟨(h n).lower,(h n).len,(h n).max_len⟩⟩
  refine ⟨T,L,S,hr,⟨(h 0).src.bounds,fun n => (h n).cost⟩,⟨D.wide,⟨?_,?_⟩,?_⟩,?_⟩
  · exact fun _ he => Eventually.of_forall fun n => (h n).upper.trans he.le
  · intro e he
    apply frequently_atTop.mpr
    intro k
    obtain ⟨n,hn,hh⟩ := hT (k+1)
    refine ⟨n-1,by omega,?_⟩
    unfold T
    rwa [Nat.sub_add_cancel (by omega),hh]
  · intro i hi
    have h₀ := (h 0).src.band i hi
    refine ⟨Data.one hi,fun n => (g n).U i,
      ⟨⟨(ann hi).trans h₀.1,h₀.2.trans (mlt hi).le⟩,fun n => (h n).score _ hi⟩,?_,?_⟩
    · exact fun _ he => Eventually.of_forall fun n => he.le.trans ((h n).src.band _ hi).1
    exact fun e he => frequently_atTop.mpr (hU i hi e he)
  intro n
  rw [rate,le_div_iff₀ (by linarith only [hr.low n])]
  have he : S n + d*(1+T n) ≤ 2+v := (h n).pays
  linarith only [he,mul_pos B.hv (zero_lt_one.trans (hr.low n))]

theorem sufficient_local (hd : 0 ≤ d) (h : Test D d) {a b : ℝ} (hab : a < b) :
    (D.E ∩ Ioo a b).Nonempty ∧ ENNReal.ofReal d ≤ dimH (D.E ∩ Ioo a b) := by
  constructor
  · obtain ⟨T,L,S,hr,hs,hp,_⟩ := model (show Budget D d 1 from ⟨hd,one_pos,h⟩)
    have hd' : 0 < 1/(1+(D.W-D.x)/D.a D.x) :=
      div_pos one_pos (add_pos one_pos (div_pos (sub_pos.mpr (below D.mem)) D.ap))
    have hl := large_dim hd'.le (local_large hr hs hp hd'
      (Eventually.of_forall (rate_floor hr hs)) hab)
    by_contra! he
    unfold Data.E at he
    rw [he,dimH_empty] at hl
    exact (ENNReal.ofReal_pos.mpr hd').not_ge hl
  apply dim_of_smaller
  intro e he h₁
  obtain ⟨T,L,S,hr,hs,hp,hu⟩ := model (show Budget D d (d-e) from ⟨hd,sub_pos.mpr h₁,h⟩)
  exact local_large hr hs hp he (Eventually.of_forall fun n => by simpa using hu n) hab

theorem sufficient (hd : 0 ≤ d) (h : Test D d) : D.AtLeast d := by
  obtain ⟨he,hb⟩ := sufficient_local hd h (show (0:ℝ) < 1 from one_pos)
  exact ⟨he.mono inter_subset_left,hb.trans (dimH_mono inter_subset_left)⟩

end Flow
end Sumsets.Spectra.Many
