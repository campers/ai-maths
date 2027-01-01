module

public import SpectrumMaps
public import SpectrumEndpoints

/-! The fixed scalars in the finite test for rational input data. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Alg
open Sumsets.Spectra.Many Polynomial

variable {d a b c x y z t i j r p : ℝ} {P Q B : Entry} {m n : ℕ} {D : Data} {L : Filter ℝ} {u f g : ℝ → ℝ} {R : Shift d L u}

namespace Inputs

open Many.Data

theorem time (h : Inputs D) : Rational D.W := h.1
theorem arg (h : Inputs D) (hi : i ∈ D.I) : Rational i := (h.2 _ hi).1
theorem level (h : Inputs D) (hi : i ∈ D.I) : Rational (D.a i) := (h.2 _ hi).2
theorem cap (h : Inputs D) (hi : i ∈ D.I) : Rational (D.M i) :=
  (h.time.sub (h.arg hi)).div h.time
theorem cutoff (h : Inputs D) (hi : i ∈ D.I) : Rational (cut D i) :=
  (h.level hi).div (h.cap hi)
theorem step (h : Inputs D) : Rational D.growth :=
  (h.arg D.mem).div (Rational.one.sub (h.level D.mem))
theorem start (h : Inputs D) : Rational D.base :=
  ((h.level D.mem).mul (h.time.sub Rational.one)).div
    ((h.time.sub (h.arg D.mem)).sub (h.level D.mem))
theorem price (h : Inputs D) : Rational ((D.base+D.W-1)/D.W) :=
  ((h.start.add h.time).sub Rational.one).div h.time

end Inputs
end Sumsets.Spectra.Alg
