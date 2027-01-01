module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
The two groups in J.-L. Nicolas, Acta Arith. 96 (2000), pp. 175–177.
This file and the question files use only Mathlib definitions.
-/

@[expose] public noncomputable section
namespace Nicolas

def orders (H : Type) [Monoid H] : Set ℕ :=
  {m | ∃ a : H, IsOfFinOrder a ∧ orderOf a = m}

def g (n : ℕ) : ℕ := sSup (orders (Equiv.Perm (Fin n)))
def G (n : ℕ) : ℕ := sSup (orders (Matrix.GeneralLinearGroup (Fin n) ℤ))

/-- Both suprema really are greatest elements for positive dimensions. -/
def Attained : Prop :=
  ∀ n : ℕ, 0 < n →
    IsGreatest (orders (Equiv.Perm (Fin n))) (g n) ∧
    IsGreatest (orders (Matrix.GeneralLinearGroup (Fin n) ℤ)) (G n)

end Nicolas
