module

public import SumsetCriterion

/-! Products are pointwise subsets of ℝ. Only definitions from the sum question are imported. -/

public section
noncomputable section
open Set
open scoped Pointwise ENNReal MeasureTheory
namespace Sumsets

/-- No rational target is silently discarded. Zero is treated separately. -/
@[expose] def ProductCriterion : Prop :=
  ∀ r : ℝ, 2 ≤ r →
    (∀ s : ℝ, r ≤ s →
      (Exact r * Exact s)ᶜ = {0} ∪ Obstruction r s ∧
      Exact r * Exact s = Low r * High s) ∧
    (Exact r * {x | Liouville x})ᶜ = {0} ∪ ObstructionInf r ∧
    Exact r * {x | Liouville x} = Low r * {x | Liouville x}

/-- This comparison includes both infinite exponents. -/
@[expose] def ProductAgreement : Prop :=
  ∀ A B : Set ℝ, ExponentClass A → ExponentClass B →
    A * B = (A + B) \ {0}

/-- In every open interval the first factor can encode an arbitrary binary sequence. -/
@[expose] def ManyFactors (z : ℝ) (A B : Set ℝ) : Prop :=
  ∀ a b : ℝ, a < b → ∃ f : (ℕ → Bool) → ℝ, Function.Injective f ∧
    ∀ ω, f ω ∈ Ioo a b ∧ f ω ∈ A ∧ z / f ω ∈ B

@[expose] def LocalProducts : Prop :=
  ∀ A B : Set ℝ, ExponentClass A → ExponentClass B →
    ∀ z ∈ A * B, ManyFactors z A B

@[expose] def AtLeast (r : ℝ) (A : Set ℝ) :=
  (∃ s : ℝ, r ≤ s ∧ A = Exact s) ∨ A = {x | Liouville x}

/-- Problem 5 of arXiv:2002.08228v5. The bounds strengthen (20)–(22),
including when the smaller prescribed order equals two. -/
@[expose] def ProblemFive : Prop :=
  (∀ r : ℝ, 2 ≤ r → ∀ A B : Set ℝ, AtLeast r A → AtLeast r B →
    (∀ u : ℝ, 2 ≤ u → u ≤ r → Exact u ⊆ A * B) ∧
    dimH ((A * B)ᶜ) ≤ ENNReal.ofReal (2/r) ∧ μH[2/r] ((A * B)ᶜ) = 0) ∧
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 2 ≤ R ∧ ∀ A B : Set ℝ, AtLeast R A → AtLeast R B →
    dimH ((A * B)ᶜ) < ENNReal.ofReal ε

/-- Exponents beyond any common lower bound, including just finite pairs.
The exact uniform price is approached strictly along the finite ray. -/
@[expose] def SharpFamily : Prop :=
  ∀ r : ℝ, 2 ≤ r →
    {z | ∀ A B : Set ℝ, AtLeast r A → AtLeast r B → z ∈ A * B} = Exact r * {x | Liouville x} ∧
    {z | ∀ a b : ℝ, r ≤ a → r ≤ b → z ∈ Exact a * Exact b} = Exact r * {x | Liouville x} ∧
    (∀ s : ℝ, r ≤ s → dimH ((Exact r * Exact s)ᶜ) < ENNReal.ofReal (2/r)) ∧
    Filter.Tendsto (fun s : ℝ => dimH ((Exact r * Exact s)ᶜ))
      Filter.atTop (nhds (ENNReal.ofReal (2/r)))

@[expose] def ProductClassification : Prop :=
  ∀ r : ℝ, 2 ≤ r →
    Exact r * Exact r = {x | x ≠ 0} ∧
    (∀ s : ℝ, r < s → s ≤ r*(r+1) → Exact r * Exact s = {z | Irrational z}) ∧
    (∀ s : ℝ, r*(r+1) < s →
      dimH ((Exact r * Exact s)ᶜ) = ENNReal.ofReal (Lower r s) ∧
      μH[Lower r s] ((Exact r * Exact s)ᶜ) = 0) ∧
    dimH ((Exact r * {x | Liouville x})ᶜ) = ENNReal.ofReal (2/r) ∧
    μH[2/r] ((Exact r * {x | Liouville x})ᶜ) = 0

@[expose] def UniversalProducts : Set ℝ :=
  {z | ∀ A B : Set ℝ, ExponentClass A → ExponentClass B → z ∈ A * B}

@[expose] def CommonProducts : Prop :=
  UniversalProducts = Exact 2 * {x | Liouville x} ∧
    UniversalProducts = UniversalSums ∧ dimH (UniversalProductsᶜ) = 1 ∧
    MeasureTheory.volume (UniversalProductsᶜ) = 0 ∧
    ∀ A B : Set ℝ, ExponentClass A → ExponentClass B → MeasureTheory.volume ((A * B)ᶜ) = 0

@[expose] def ThreeFactors : Prop :=
  ∀ A B C : Set ℝ, ExponentClass A → ExponentClass B → ExponentClass C →
    A * B * C = {z | z ≠ 0}

end Sumsets
