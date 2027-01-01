module

public import SpectrumDuo

/-! Exact rational arithmetic for Proposition 4. The stopping condition refers only to rational inputs. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Duo

@[expose] def ratCost (x a t : ℚ) := a*(t-1)/(t-x-a)

@[expose] def ratValue (x a t : ℚ) := (2-ratCost x a t)/(1+t)

@[expose] def ratHistory (W x y a b : ℚ) : ℕ → ℚ
  | 0 => 1
  | n+1 => max (a*ratHistory W x y a b n/(W-x)) ((a*ratHistory W x y a b n-b)/(y-x))

@[expose] def ratPrefix (W x y a b : ℚ) : ℕ → ℚ
  | 0 => a
  | n+1 => ratPrefix W x y a b n+(x-1+a)*ratHistory W x y a b (n+1)

@[expose] def ratVisit (W x y a b : ℚ) (n : ℕ) : ℚ :=
  if b = 0 then ratCost x a y
  else ratPrefix W x y a b n+(ratCost x a W-a)*ratHistory W x y a b n

@[expose] def ready (W x y a b : ℚ) (n : ℕ) := b = 0 ∨ a*ratHistory W x y a b n ≤ b

@[expose] def ratAnswer (W x y a b : ℚ) (n : ℕ) :=
  if a = 0 then 2/(1+W)
  else min (ratValue x a W)
    (ratValue x a (x+a+a*(x-1+a)/(ratVisit W x y a b n-a)))

@[expose] def Evaluation : Prop :=
  ∀ W x y a b : ℚ, 1 ≤ x → x < y → y < W → (two W x y a b).Nonempty →
    (∃ n, ready W x y a b n) ∧ ∀ n, ready W x y a b n →
      0 < ratAnswer W x y a b n ∧
      dimH (two W x y a b) = ENNReal.ofReal (ratAnswer W x y a b n)

end Sumsets.Spectra.Duo
