module

public import SpectrumShapeQuestion

/-! The two real intervals in §9, expressed using the dimension at their endpoints. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Intervals
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

/-- Left and right endpoints use respectively a = 1 and a = ℓ. -/
@[expose] def edge (n : ℕ) (a N : ℝ) : Prop :=
  66822 ≤ N ∧ Drive second (dim N) (cOf N) 1 n ∧ qOf N = a*second.Q (dim N) 1 n

@[expose] def endpoint (n : ℕ) (a : ℝ) := sInf {N : ℝ | edge n a N}
@[expose] def start (n : ℕ) := endpoint n 1
@[expose] def finish (n : ℕ) := endpoint n second.ell

/-- Both boundaries are included in the first interval. On the open transition,
there is one additional jump whose initial fraction lies strictly between zero and one. -/
@[expose] def TwoIntervals : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    (∀ a ∈ Icc 1 second.ell, ∀ N : ℝ, edge n a N ↔ N = endpoint n a) ∧
    start n < finish n ∧ finish n < start (n+1) ∧
    (∀ N ∈ Icc (start n) (finish n), Drive second (dim N) (cOf N) 1 n) ∧
    ∀ N ∈ Ioo (finish n) (start (n+1)), ∃ θ ∈ Ioo (0:ℝ) 1,
      Drive second (dim N) (cOf N) θ (n+1)

end Sumsets.Spectra.IntegerFamily.Intervals
