module

public import SpectrumPairQuestion

/-! The two-argument formula (10), with a supremum of finite partial sums for G. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Duo

@[expose] def Allowed (W x y a b : ℝ) : Prop :=
  1 ≤ x ∧ x < y ∧ y < W ∧ 0 < a ∧ a ≤ (W-x)/W ∧ 0 ≤ b ∧
    (1-b)/y ≤ (1-a)/x ∧ b/(W-y) ≤ a/(W-x)

@[expose] def turn (x y a b : ℝ) := x+a*(y-x)/(a-b)

@[expose] def history (W x y a b : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => max (a*history W x y a b n/(W-x)) ((a*history W x y a b n-b)/(y-x))

@[expose] def partialCost (W x y a b : ℝ) (n : ℕ) : ℝ :=
  a+(x-1+a)*∑ j ∈ Finset.range n, history W x y a b (j+1)

@[expose] def visitCost (W x y a b : ℝ) :=
  sSup (Set.range (partialCost W x y a b))

@[expose] def inverse (x a g : ℝ) := x+a+a*(x-1+a)/(g-a)

@[expose] def answer (W x y a b : ℝ) :=
  min (value x a W) (value x a (inverse x a (visitCost W x y a b)))

@[expose] def PairFormula : Prop :=
  ∀ W x y a b : ℝ, Allowed W x y a b →
    0 < answer W x y a b ∧ dimH (two W x y a b) = ENNReal.ofReal (answer W x y a b)

@[expose] def PairRational : Prop :=
  ∀ W x y a b : ℚ, 1 ≤ x → x < y → y < W → (two W x y a b).Nonempty →
    ∃ d : ℚ, 0 < d ∧ dimH (two W x y a b) = ENNReal.ofReal d

end Sumsets.Spectra.Duo
