module

public import OrderQuestions
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Prime.Basic

/-! The conjectures on pp. 177 and 194 of Nicolas (2000), including error bounds. -/

@[expose] public noncomputable section
namespace Nicolas
open Filter Asymptotics Real
open scoped Topology

def Ratio : Prop :=
  (∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ n : ℕ in atTop, (G n : ℝ) / g n = (log n) ^ (1 + e n) ∧
      |e n| ≤ 3000 / log (log (log n))) ∧
  Tendsto (fun n : ℕ => log ((G n : ℝ) / g n) / log (log n)) atTop (𝓝 1)

/-- Both inclusive cutoffs from (5.20)–(5.23). For every sufficiently large
x the exponents are at least one, so natural subtraction in the sum is exact. -/
def Cutoffs (a b : ℝ → ℕ → ℕ) : Prop :=
  ∀ x : ℝ, 0 < x → 100 ≤ log x → ∀ p : ℕ, p.Prime → (p : ℝ) ≤ x →
    1 ≤ a x p ∧ 1 ≤ b x p ∧
    (∀ k : ℤ, k ≤ (a x p : ℤ) ↔
      (p : ℝ) ^ k ≤ p / ((p : ℝ) - 1) * log p * (x / log x)) ∧
    (∀ k : ℤ, k ≤ (b x p : ℤ) ↔
      (p : ℝ) ^ k ≤ (p : ℝ)^2 / ((p : ℝ) - 1)^2 * log p * ((x - 1) / log x))

def primeSum (a : ℝ → ℕ → ℕ) (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Ioc 1 ⌊x⌋₊).filter Nat.Prime, (p : ℝ) ^ (a x p - 1)

def mainTerm (x : ℝ) : ℝ := x / log x * log (log x)

def Sums : Prop :=
  ∃ a b : ℝ → ℕ → ℕ, Cutoffs a b ∧
    primeSum a ~[atTop] mainTerm ∧ primeSum b ~[atTop] mainTerm ∧
    ∀ᶠ x : ℝ in atTop,
      |primeSum a x / mainTerm x - 1| ≤ 1300 / log (log (log x)) ∧
      |primeSum b x / mainTerm x - 1| ≤ 1300 / log (log (log x))

end Nicolas
