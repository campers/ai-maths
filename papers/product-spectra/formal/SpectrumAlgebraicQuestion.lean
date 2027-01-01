module

public import SpectrumTestQuestion

/-! Algebraicity in Theorem 1 for every finite set of rational inputs, including all-zero and empty lists. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Alg
open Sumsets.Spectra.Many Polynomial


/-- Rationality is imposed on the data, including all argument positions. -/
@[expose] def Rational (x : ℝ) : Prop := ∃ q : ℚ, (q:ℝ) = x

@[expose] def Inputs (D : Data) : Prop :=
  Rational D.W ∧ ∀ i ∈ D.I, Rational i ∧ Rational (D.a i)

@[expose] def AlgebraicDimension : Prop :=
  ∀ W : ℝ, 1 < W → Rational W → ∀ (I : Set ℝ) (a : ℝ → ℝ), I.Finite →
    (∀ i ∈ I, 1 ≤ i ∧ i < W ∧ Rational i ∧ Rational (a i)) →
    (levels W I a).Nonempty → IsAlgebraic ℚ (dimH (levels W I a)).toReal

/-- A successful finite test at a transcendental parameter persists on a neighbourhood. -/
@[expose] def Persistence : Prop :=
  ∀ (D : Data) (d : ℝ), Inputs D → 0 < d → Transcendental ℚ d →
    Test D d → ∀ᶠ y in 𝓝 d, Test D y

end Sumsets.Spectra.Alg
