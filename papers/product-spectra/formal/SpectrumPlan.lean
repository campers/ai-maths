module

public import SpectrumQuestion

/-! Prescribed ratios and the recurrences (5). A finite initial history may have nonzero cost. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra

/-- Operational lower limit without a choice of values for unbounded sequences. -/
@[expose] def Low (v : ℕ → ℝ) (a : ℝ) : Prop :=
  (∀ b < a, ∀ᶠ n in atTop, b ≤ v n) ∧ (∀ b > a, ∃ᶠ n in atTop, v n < b)

/-- Operational upper limit. -/
@[expose] def High (v : ℕ → ℝ) (a : ℝ) : Prop :=
  (∀ b > a, ∀ᶠ n in atTop, v n ≤ b) ∧ (∀ b < a, ∃ᶠ n in atTop, b < v n)

@[expose] def RangeBounds (T L : ℕ → ℝ) (l M : ℝ) : Prop :=
  1 < l ∧ ∀ n, l ≤ T n ∧ T n ≤ L n ∧ L n ≤ M

@[expose] def Costs (T L S : ℕ → ℝ) : Prop :=
  S 0 ∈ Icc (0:ℝ) 1 ∧ ∀ n, S (n+1)*L n = S n + T n - 1

@[expose] def Scores (T L U : ℕ → ℝ) (x : ℝ) : Prop :=
  U 0 ∈ Icc (0:ℝ) 1 ∧ ∀ n, U (n+1)*L n = max (U n) (T n-x)

@[expose] def rate (T S : ℕ → ℝ) (n : ℕ) : ℝ := (2-S n)/(1+T n)

@[expose] def Prescribe (W : ℝ) (I : Set ℝ) (a : ℝ → ℝ) (T L : ℕ → ℝ) : Prop :=
  1 < W ∧ High T W ∧ ∀ x ∈ I, 1 ≤ x ∧ ∃ U, Scores T L U x ∧ Low U (a x)

/-- Critical measure conclusion when the prescribed rate is eventually attained. -/
@[expose] def Realisation : Prop :=
  ∀ (W : ℝ) (I : Set ℝ) (a : ℝ → ℝ) (T L S : ℕ → ℝ) (l M d : ℝ),
    RangeBounds T L l M → Costs T L S → Prescribe W I a T L →
    0 < d → (∀ᶠ n in atTop, d ≤ rate T S n) → LargeAt d (levels W I a)

/-- Lower bound from any prescription with bounded total ratios. -/
@[expose] def DimensionLower : Prop :=
  ∀ (W : ℝ) (I : Set ℝ) (a : ℝ → ℝ) (T L S : ℕ → ℝ) (l M d : ℝ),
    RangeBounds T L l M → Costs T L S → Prescribe W I a T L →
    Low (rate T S) d → ENNReal.ofReal d ≤ dimH (levels W I a)

end Sumsets.Spectra
