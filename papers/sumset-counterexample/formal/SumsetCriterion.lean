module

public import SumsetQuestion

/-! Statements for the converse. The only transitive dependency is Mathlib. -/

public section
noncomputable section
open Set Filter
open scoped ENNReal MeasureTheory Pointwise
namespace Sumsets

/-- At every sufficiently large scale P a reduced rational approximation is
available. The error bound depends on both P and the selected denominator. -/
@[expose] def Blocks (z t K : ℝ) : Prop :=
  ∀ᶠ P : ℝ in atTop, ∃ q : ℚ, (q.den : ℝ) ≤ P^K ∧
    |z-(q : ℝ)| ≤ 1/(P*q.den)^t

@[expose] def Obstruction (r s : ℝ) : Set ℝ :=
  {z | ∃ t K : ℝ, r < t ∧ 0 < K ∧ t*(1+K) < s ∧ Blocks z t K}

@[expose] def ObstructionInf (r : ℝ) : Set ℝ :=
  {z | ∃ t K : ℝ, r < t ∧ 0 < K ∧ Blocks z t K}

@[expose] def Membership : Prop :=
  ∀ r : ℝ, 2 ≤ r →
    (∀ s : ℝ, r ≤ s →
      (Exact r + Exact s)ᶜ = Obstruction r s ∧
      (Low r + High s)ᶜ = Obstruction r s) ∧
    (Exact r + {x | Liouville x})ᶜ = ObstructionInf r ∧
    (Low r + {x | Liouville x})ᶜ = ObstructionInf r

@[expose] def Classification : Prop :=
  ∀ r : ℝ, 2 ≤ r →
    Exact r + Exact r = Set.univ ∧
    (∀ s : ℝ, r < s → s ≤ r*(r+1) → Exact r + Exact s = {z | Irrational z}) ∧
    (∀ s : ℝ, r*(r+1) < s →
      dimH ((Exact r + Exact s)ᶜ) = ENNReal.ofReal (Lower r s) ∧
      μH[Lower r s] ((Exact r + Exact s)ᶜ) = 0) ∧
    dimH ((Exact r + {x | Liouville x})ᶜ) = ENNReal.ofReal (2/r) ∧
    μH[2/r] ((Exact r + {x | Liouville x})ᶜ) = 0

/-- The finite exact classes and the class of infinite order. -/
@[expose] def ExponentClass (A : Set ℝ) : Prop :=
  (∃ r : ℝ, 2 ≤ r ∧ A = Exact r) ∨ A = {x | Liouville x}

/-- Real numbers representable for every prescribed exponent pair. -/
@[expose] def UniversalSums : Set ℝ :=
  {z | ∀ A B : Set ℝ, ExponentClass A → ExponentClass B → z ∈ A + B}

/-- One full-measure set for the uncountable family of sums. -/
@[expose] def CommonSumset : Prop :=
  UniversalSums = Exact 2 + {x | Liouville x} ∧
    dimH (UniversalSumsᶜ) = 1 ∧ MeasureTheory.volume (UniversalSumsᶜ) = 0 ∧
    ∀ A B : Set ℝ, ExponentClass A → ExponentClass B → MeasureTheory.volume ((A + B)ᶜ) = 0

/-- Problem 4, with all three classes chosen independently. -/
@[expose] def ThreeSummands : Prop :=
  ∀ A B C : Set ℝ, ExponentClass A → ExponentClass B → ExponentClass C → A + B + C = univ

end Sumsets
