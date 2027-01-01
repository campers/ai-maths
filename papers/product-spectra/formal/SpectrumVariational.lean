module

public import SpectrumPlan

/-! Templates and attainable rates in Lemma 3, with the initial values in (5). -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra

@[expose] def Template (W : ℝ) (I : Set ℝ) (a : ℝ → ℝ) (T L S : ℕ → ℝ) : Prop :=
  1 < W ∧ High T W ∧ (∃ l > (1:ℝ), ∀ n, l ≤ T n ∧ T n ≤ L n) ∧
  S 0 = 0 ∧ Costs T L S ∧
  ∀ x ∈ I, 1 ≤ x ∧ ∃ U, U 0 = 0 ∧ Scores T L U x ∧ Low U (a x)

@[expose] def Rates (W : ℝ) (I : Set ℝ) (a : ℝ → ℝ) : Set ℝ :=
  {d | ∃ T L S, Template W I a T L S ∧ Low (rate T S) d}

/-- One positive prescription forces bounded total growth, even if not assumed up front. -/
@[expose] def LocalLower : Prop :=
  ∀ (W : ℝ) (I : Set ℝ) (a : ℝ → ℝ), (∃ x ∈ I, 0 < a x) →
    ∀ d ∈ Rates W I a, 0 < d ∧ ∀ v w : ℝ, v < w →
      (levels W I a ∩ Ioo v w).Nonempty ∧
      ENNReal.ofReal d ≤ dimH (levels W I a ∩ Ioo v w)

end Sumsets.Spectra
