module

public import SpectrumFive

/-! Tests at the class of X in every monic quadratic quotient, including nonreduced rings. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Progression

abbrev L := ZMod 11
abbrev R (a b : L) := QuadraticAlgebra L a b

@[expose] def zeta (a b : L) : R a b := QuadraticAlgebra.omega

@[expose] def test (a b : L) (k : ℕ) : R a b :=
  let z := zeta a b
  let (u,v) := pair z k
  let g := v-u
  let j := (z-4)*u
  ((4-z)*g^2-2*(z-3)*g*j)*9+j*(j-g)

@[expose] def check (a b : L) : Prop :=
  pair (zeta a b) 64 = pair (zeta a b) 4 ∧
    ∀ i : Fin 5, ∀ j : Fin 3, test a b (4+12*i.val+3*j.val) ≠ 0

instance (a b : L) : Decidable (check a b) := by unfold check; infer_instance


end Sumsets.Spectra.IntegerFamily.Progression
