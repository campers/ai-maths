module

public import SpectrumExactQuestion
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Data.ZMod.Basic

/-! The quadratic ring over five and a fast evaluation by repeated squaring. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Progression

abbrev F := ZMod 5
abbrev E := QuadraticAlgebra F 2 0

@[expose] def pair {R : Type*} [CommRing R] (z : R) : ℕ → R × R
  | 0 => (1,0)
  | k+1 =>
    let (u,v) := pair z k
    (u*(z*u+2*v),v^2-(14-2*z)*u^2)

@[expose] def value (z : E) (k : ℕ) : E :=
  let (u,v) := pair z k
  let g := 4*u+2*v
  let j := (3*z+1)*u+v
  (15-z)*g^2*3-2*(z-3)*g*j*3+4*j*(j-g)

theorem squares (t : F) : ∃ a b : F, (⟨a,b⟩ : E)^2 = algebraMap F E t := by
  revert t
  decide +kernel

set_option maxHeartbeats 3000000 in
theorem period : ∀ a b : F, pair (⟨a,b⟩ : E) 16 = pair ⟨a,b⟩ 4 := by
  decide +kernel

set_option maxHeartbeats 5000000 in
theorem table : ∀ k : Fin 16, 1 ≤ k.val → k.val % 12 ≠ 4 → k.val % 12 ≠ 7 →
    k.val % 12 ≠ 10 → ∀ a b : F, value ⟨a,b⟩ k.val ≠ 0 := by
  decide +kernel

end Sumsets.Spectra.IntegerFamily.Progression
