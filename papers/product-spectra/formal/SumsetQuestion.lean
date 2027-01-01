module

public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleWith

/-! Statements for exact exponents. This file imports only Mathlib. -/

public section
noncomputable section
open Filter Set
open scoped Pointwise MeasureTheory ENNReal

namespace Sumsets

/-- The admissible approximation exponents with arbitrarily large denominators. -/
@[expose] def Orders (x : ℝ) : Set ℝ :=
  {r | ∃ᶠ b : ℕ in atTop, ∃ a : ℤ, x ≠ (a : ℝ) / b ∧
    |x - (a : ℝ) / b| < 1 / (b : ℝ) ^ r}

/-- The exact class. An IsLUB avoids any convention for the supremum of an unbounded set. -/
@[expose] def W (r : ℝ) : Set ℝ := {x | Irrational x ∧ IsLUB (Orders x) r}

/-- Equation (6) of arXiv:2002.08228v5. Count distinct rationals in lowest
terms and allow equality in the approximation bound. -/
@[expose] def RationalOrders (x : ℝ) : Set ℝ :=
  {u | {q : ℚ | |x - (q : ℝ)| ≤ 1 / (q.den : ℝ)^u}.Infinite}

@[expose] def Exact (r : ℝ) : Set ℝ := {x | IsLUB (RationalOrders x) r}

/-- The finite and infinite exponents agree with the denominator convention. -/
@[expose] def Agreement : Prop :=
  (∀ r : ℝ, 2 ≤ r → W r = Exact r) ∧
  ({x : ℝ | Liouville x} = {x | ¬ BddAbove (RationalOrders x)}) ∧
  ({x : ℝ | Liouville x} = {x | ¬ BddAbove (Orders x)})

/-- Irrational summands of finite exponent at most r. -/
@[expose] def Low (r : ℝ) : Set ℝ := {y | ∃ t : ℝ, t ≤ r ∧ y ∈ W t}

/-- Irrational summands of exponent at least s, including the infinite exponent. -/
@[expose] def High (s : ℝ) : Set ℝ := {x | (∃ t : ℝ, s ≤ t ∧ x ∈ W t) ∨ Liouville x}

/-- Approximants of order w on the indicated range of scales. -/
@[expose] def Scales (z w θ C : ℝ) : Prop :=
  ∀ T : ℝ, 1 ≤ T → ∃ q : ℕ, T < q ∧ (q : ℝ) ≤ C * T ^ θ ∧
    ∃ p : ℤ, |z - (p : ℝ) / q| ≤ 1 / (q : ℝ) ^ w

/-- The same set works for all pairs in the indicated range, including
every Liouville input. The finite inequality is written without division. -/
@[expose] def Avoids (F : Set ℝ) (w θ : ℝ) : Prop :=
  ∀ r : ℝ, 2 ≤ r → r < w →
    (∀ s : ℝ, r * (w-r + θ*r) < (w-r)*s → F ⊆ (Low r + High s)ᶜ) ∧
    F ⊆ (Low r + {x : ℝ | Liouville x})ᶜ

@[expose] def Matching : Prop :=
  ∀ (F : Set ℝ) (w θ C : ℝ), 2 < w → 1 ≤ θ → 1 ≤ C →
    (∀ z ∈ F, Scales z w θ C) → Avoids F w θ

/-- The uniform condition with some fixed constant. -/
@[expose] def AllScales (w θ : ℝ) : Set ℝ := {z | ∃ C : ℝ, 1 ≤ C ∧ Scales z w θ C}

@[expose] def D (w θ : ℝ) : ℝ := (2*θ-w)/(θ-1)/w

@[expose] def Witness (w θ C : ℝ) (F : Set ℝ) : Prop :=
  1 ≤ C ∧ IsCompact F ∧ (∀ z ∈ F, Irrational z ∧ Scales z w θ C) ∧
  μH[D w θ] F = ∞ ∧ dimH F = ENNReal.ofReal (D w θ) ∧ Avoids F w θ ∧
  (θ = w-1 → F ⊆ W w)

@[expose] def Family : Prop :=
  ∀ w θ : ℝ, 2 < w → w-1 ≤ θ → ∃ C : ℝ, ∃ F : Set ℝ, Witness w θ C F

@[expose] def Spectrum : Prop :=
  ∀ w θ : ℝ, 2 < w → 1 ≤ θ →
    (θ < w-1 → ∀ z ∈ AllScales w θ, ¬Irrational z) ∧
    (w-1 ≤ θ → dimH (AllScales w θ) = ENNReal.ofReal (D w θ) ∧
      μH[D w θ] (AllScales w θ) = ∞) ∧
    (θ = w-1 → ∀ z ∈ AllScales w θ, Irrational z → z ∈ W w)

/-- The two branches use a = (s-r)/r². -/
@[expose] def Lower (r s : ℝ) : ℝ :=
  let a := (s-r)/r^2
  if s ≤ 2*r^2 then (s-r*(r+1))/(r*(s-2*r))
  else ((a*Real.sqrt (2*r)-Real.sqrt (a*(r-2)+1))/(a*r+1))^2

@[expose] def Bounds : Prop :=
  ∀ r : ℝ, 2 ≤ r →
    (∀ s : ℝ, r * (r + 1) < s →
      ENNReal.ofReal (Lower r s) ≤ dimH ((Low r + High s)ᶜ)) ∧
    ENNReal.ofReal (2/r) ≤ dimH ((Low r + {x : ℝ | Liouville x})ᶜ)

/-- The finite part of Conjecture 2 in arXiv:2002.08228v5, page 11. -/
@[expose] def FiniteConjecture : Prop :=
  ∀ r s : ℝ, 2 ≤ r → 2 ≤ s → dimH ((Exact r + Exact s)ᶜ) = 0

end Sumsets
