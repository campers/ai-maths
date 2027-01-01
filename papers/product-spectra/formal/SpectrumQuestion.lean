module

public import ProductRateQuestion
public import ProductFibreQuestion

/-! Uniform exponents and joint levels, with the notation of §§1–5. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra

/-- Equation (1), with the first argument of the product criterion shifted by one. -/
@[expose] def f (z x : ℝ) : ℝ := uniformOrder z (1+x)

/-- At the ordinary exponent 1 + W, prescribe the values on an arbitrary domain. -/
@[expose] def levels (W : ℝ) (S : Set ℝ) (a : ℝ → ℝ) : Set ℝ :=
  {z ∈ Exact (1+W) | ∀ x ∈ S, f z x = a x}

@[expose] def one (W x a : ℝ) : Set ℝ :=
  {z ∈ Exact (1+W) | f z x = a}

@[expose] def two (W x y a b : ℝ) : Set ℝ :=
  {z ∈ Exact (1+W) | f z x = a ∧ f z y = b}

/-- Normalised cost at a jump of ratio T, on the domain x + a < T. -/
@[expose] def cost (x a T : ℝ) := a*(T-1)/(T-x-a)

@[expose] def value (x a T : ℝ) := (2-cost x a T)/(1+T)

/-- Non-σ-finiteness is required for the Hausdorff measure at the exact dimension. -/
@[expose] def size (A : Set ℝ) (d : ℝ) : Prop :=
  0 < d ∧ dimH A = ENNReal.ofReal d ∧ LargeAt d A

@[expose] def OneValue : Prop :=
  ∀ W x a : ℝ, 1 ≤ x → x < W →
    ((one W x a).Nonempty ↔ 0 ≤ a ∧ a ≤ (W-x)/W) ∧
    (0 ≤ a → a ≤ (W-x)/W → size (one W x a) (value x a W))

/-- This includes endpoints and infinite sets of arguments. -/
@[expose] def CommonSlope : Prop :=
  ∀ W t : ℝ, 1 < W → 0 ≤ t → t ≤ 1/W → ∀ S : Set ℝ, S ⊆ Ico 1 W →
    (S.Nonempty ∨ t = 0) →
    size (levels W S (fun x => t*(W-x))) ((2-t*(W-1)/(1-t))/(1+W))

@[expose] def PairTest : Prop :=
  ∀ W x y a b : ℝ, 1 ≤ x → x < y → y < W →
    ((two W x y a b).Nonempty ↔ 0 ≤ a ∧ a ≤ (W-x)/W ∧ 0 ≤ b ∧
      (1-b)/y ≤ (1-a)/x ∧ b/(W-y) ≤ a/(W-x))

@[expose] def RationalOne : Prop :=
  ∀ W x a : ℚ, 1 ≤ x → x < W → (one W x a).Nonempty →
    ∃ d : ℚ, 0 < d ∧ dimH (one W x a) = ENNReal.ofReal d

end Sumsets.Spectra
