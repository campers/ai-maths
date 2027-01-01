module

public import SpectrumVariational

/-! Statement of Lemma 3 with an arbitrary argument set having a least element. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra

/-- The distinguished argument is least and has positive prescribed value. -/
@[expose] def First (W : ℝ) (I : Set ℝ) (a : ℝ → ℝ) (x : ℝ) : Prop :=
  x ∈ I ∧ 1 ≤ x ∧ x < W ∧ 0 < a x ∧ ∀ y ∈ I, x ≤ y

@[expose] def Variational : Prop :=
  ∀ (W : ℝ) (I : Set ℝ) (a : ℝ → ℝ) (x : ℝ), First W I a x →
    ((levels W I a).Nonempty ↔ (Rates W I a).Nonempty) ∧
    dimH (levels W I a) = ⨆ d ∈ Rates W I a, ENNReal.ofReal d

end Sumsets.Spectra
