module

public import SpectrumCompact

/-! The exact cost and all floors survive at the Hausdorff dimension. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Many

variable {D : Data} {i j d t v w : ℝ}

open Centre

theorem visit_limits : VisitLimits := by
  intro D d h j hj
  let A n := Classical.choice (sampling h hj (tp n) n)
  have hb (i : ℝ) (hi : i ∈ D.I) (k : ℤ) : D.a i ≤ U A i k :=
    le_of_tendsto_of_tendsto (minus _) (height A hi k)
      ((inside k).mono fun n hn => ((A n).scores i hi k hn).1.1)
  refine ⟨⟨T A,L A,S A,U A,?_,?_,?_,?_,?_⟩,
    le_antisymm (le_of_tendsto_of_tendsto (height A hj 0) (plus _)
      (Eventually.of_forall fun n => (A n).centre)) (hb _ hj 0)⟩
  · intro k
    exact ⟨ge_of_tendsto (jump A k) ((inside k).mono fun n hn => ((A n).range k hn).1),
      le_of_tendsto_of_tendsto (jump A k) (total A k)
        ((inside k).mono fun n hn => ((A n).range k hn).2.1),
      le_of_tendsto_of_tendsto (jump A k) (plus _)
        ((inside k).mono fun n hn => ((A n).range k hn).2.2)⟩
  · intro k
    exact le_of_tendsto_of_tendsto (((minus _).mul (total A k)).const_add _) (jump A k)
      ((inside k).mono fun n hn => (A n).main k hn)
  · intro k
    refine ⟨isClosed_Icc.mem_of_tendsto (Centre.cost A k)
      ((inside k).mono fun n hn => ((A n).cost k hn).1),?_⟩
    exact tendsto_nhds_unique (((Centre.cost A (k+1)).mul (total A k)).congr'
      ((inside k).mono fun n hn => ((A n).cost k hn).2)) (((Centre.cost A k).add (jump A k)).sub_const _)
  · intro i hi k
    refine ⟨⟨hb i hi k,le_of_tendsto (height A hi k)
      ((inside k).mono fun n hn => ((A n).scores i hi k hn).1.2)⟩,?_⟩
    exact tendsto_nhds_unique (((height A hi (k+1)).mul (total A k)).congr'
      ((inside k).mono fun n hn => ((A n).scores i hi k hn).2))
      ((height A hi k).max ((jump A k).sub_const i))
  · intro k
    exact le_of_tendsto ((Centre.cost A k).add ((minus _).mul ((jump A k).const_add _)))
      ((inside k).mono fun n hn => (A n).budget k hn)

end Sumsets.Spectra.Many
