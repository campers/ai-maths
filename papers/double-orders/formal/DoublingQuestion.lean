module

public import OrderQuestions
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Nicolas (2000), following Proposition 2, pp. 182–183. -/

@[expose] public noncomputable section
namespace Nicolas
open Filter Real MeasureTheory

def cycle (m : ℕ) := ∑ p ∈ m.primeFactors, p ^ m.factorization p

def matrix (m : ℕ) :=
  ∑ p ∈ m.primeFactors.filter (fun p => 2 < p ^ m.factorization p),
    (p ^ m.factorization p).totient

/-- Ties go to the largest positive integer. -/
def Largest (cost : ℕ → ℕ) (ρ : ℝ) (m : ℕ) : Prop :=
  0 < m ∧ ∀ k : ℕ, 0 < k →
    ρ * log k - cost k ≤ ρ * log m - cost m ∧
    (ρ * log k - cost k = ρ * log m - cost m → k ≤ m)

def prices : Set ℝ :=
  {z | ∃ m : ℕ, Largest cycle (exp z) m ∧ Largest matrix (exp z) (2*m)}

def Doubling : Prop :=
  MeasurableSet prices ∧
  (∀ᶠ T : ℝ in atTop, T/250 ≤ volume.real (Set.Ico 0 T ∩ prices)) ∧
  (∀ R : ℝ, ∃ ρ : ℝ, 0 < ρ ∧ R < ρ ∧
    ∃ m : ℕ, Largest cycle ρ m ∧ Largest matrix ρ (2*m))

/-- Infinitely many distinct values. The two dimensions are independent. -/
def Intersection : Prop :=
  (Set.image G (Set.Ici 1) ∩ Set.image (fun d => 2*g d) (Set.Ici 1)).Infinite

end Nicolas
