module

public import SpectrumFormula

/-! Exact limits centred on each prescribed visit, even at the Hausdorff dimension. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Many

/-- The conditions (4) at a finite argument set, with positive first value. -/
structure Data where
  W : ℝ
  I : Set ℝ
  a : ℝ → ℝ
  x : ℝ
  finite : I.Finite
  first : First W I a x
  cap : ∀ i ∈ I, i < W ∧ 0 ≤ a i ∧ a i ≤ (W-i)/W
  pair : ∀ i ∈ I, ∀ j ∈ I, i < j →
    (1-a j)/j ≤ (1-a i)/i ∧ a j/(W-j) ≤ a i/(W-i)

namespace Data

@[expose] def E (D : Data) := levels D.W D.I D.a

@[expose] def M (D : Data) (i : ℝ) := (D.W-i)/D.W

@[expose] def growth (D : Data) := D.x/(1-D.a D.x)

@[expose] def base (D : Data) := cost D.x (D.a D.x) D.W

@[expose] def AtLeast (D : Data) (d : ℝ) := D.E.Nonempty ∧ ENNReal.ofReal d ≤ dimH D.E

end Data

/-- A limiting record at each integer, including the entire past of a visit. -/
structure Orbit (D : Data) (d : ℝ) where
  T : ℤ → ℝ
  L : ℤ → ℝ
  S : ℤ → ℝ
  U : ℝ → ℤ → ℝ
  range : ∀ n, 1 ≤ T n ∧ T n ≤ L n ∧ T n ≤ D.W
  main : ∀ n, D.x + D.a D.x * L n ≤ T n
  cost : ∀ n, S n ∈ Icc (0:ℝ) 1 ∧ S (n+1)*L n = S n + T n - 1
  scores : ∀ i ∈ D.I, ∀ n, U i n ∈ Icc (D.a i) 1 ∧ U i (n+1)*L n = max (U i n) (T n-i)
  budget : ∀ n, S n + d*(1+T n) ≤ 2

@[expose] def VisitLimits : Prop :=
  ∀ (D : Data) (d : ℝ), D.AtLeast d → ∀ j ∈ D.I, ∃ A : Orbit D d, A.U j 0 = D.a j

end Sumsets.Spectra.Many
