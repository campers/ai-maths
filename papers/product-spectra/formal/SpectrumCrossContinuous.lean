module

public import SpectrumCrossing

/-! Continuity of the clock and crossing equation in all inputs, and existence of a rate for each first jump. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {d e θ φ c b N : ℝ} {n j : ℕ}


section Continuity

variable {X : Type} [TopologicalSpace X] {s : Set X} {v w a : X → ℝ}
  (hv : ContinuousOn v s) (hw : ContinuousOn w s)
  (hd : MapsTo v s domain) (he : MapsTo w s unit)
include hv hw hd

theorem cont_head : ContinuousOn (fun x => second.headRatio (v x) (w x)) s := by
  have ht : ContinuousOn (fun x => second.t (v x) 0) s := by
    simp only [t,Family.s]
    exact (continuousOn_const.div hv fun _ h => (dp (hd h)).ne').sub continuousOn_const
  exact continuousOn_const.add (hw.mul (ht.sub continuousOn_const))

include he

theorem cont_pair (n : ℕ) :
    ContinuousOn (fun x => second.S (v x) (w x) n) s ∧
    ContinuousOn (fun x => second.T (v x) (w x) n) s := by
  induction n with
  | zero =>
    simp only [S,T_start]
    exact ⟨continuousOn_const,cont_head hv hw hd⟩
  | succ k ih =>
    have hc : ContinuousOn (fun x => second.S (v x) (w x) (k+1)) s := by
      simp only [S_step,len_eq]
      exact continuousOn_const.add (((ih.1.add continuousOn_const).sub continuousOn_const).div
        (continuousOn_const.mul (ih.2.sub continuousOn_const)) fun x h =>
          (show 0 < 4*(second.T (v x) (w x) k - 3) by
            linarith only [tl (hd h) (he h) k]).ne')
    refine ⟨hc,?_⟩
    simp only [T_pos_index (Nat.succ_pos k)]
    exact ((continuousOn_const.sub hc).div hv fun _ h =>
      (dp (hd h)).ne').sub continuousOn_const

theorem cont_time (n : ℕ) : ContinuousOn (fun x => second.Q (v x) (w x) n) s := by
  induction n with
  | zero => simp only [Q]; exact continuousOn_const
  | succ k ih =>
    simp only [Q,len_eq]
    exact ih.mul (continuousOn_const.mul
      ((cont_pair hv hw hd he k).2.sub continuousOn_const))

theorem cont_residual (ha : ContinuousOn a s) (n : ℕ) :
    ContinuousOn (fun x => residual (a x) (v x) (w x) n) s := by
  obtain ⟨hs,ht⟩ := cont_pair hv hw hd he n
  exact (ht.sub continuousOn_const).sub (ha.mul (continuousOn_const.add
    ((ht.sub continuousOn_const).div hs (fun _ h => (sp (hd h) (he h) n).ne'))))

end Continuity

theorem exists_cross (hc : c ∈ rangeC) (he : θ ∈ unit)
    (hn : 1 ≤ n) (ht : 2 ≤ n ∨ θ = 1) : ∃ d, Cross c d θ n := by
  have h : ContinuousOn (fun d => residual c d θ n) domain :=
    cont_residual continuousOn_id continuousOn_const (fun _ hv => hv) (fun _ _ => he)
      continuousOn_const n
  obtain ⟨d,hd,hr⟩ := intermediate_value_Icc' ends_lt.le h
    (show (0:ℝ) ∈ Icc (residual c second.D θ n) (residual c second.low θ n) from
      ⟨(right_residual hc he n).le,(left_residual hc he hn ht).le⟩)
  exact ⟨d,hc,hd,he,hn,hr⟩

end Sumsets.Spectra.IntegerFamily
