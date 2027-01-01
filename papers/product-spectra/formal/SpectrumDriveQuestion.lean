module

public import SpectrumPassQuestion

/-! The transition in §9. Only the first ratio after the visit is allowed to fall short of its budget. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Three
open Sumsets.Spectra.Many Family


namespace Family

variable (F : Family) (d θ : ℝ)

/-- Interpolate the first jump between the stationary and the maximal ratio. -/
@[expose] def headRatio := F.u + θ * (F.t d 0 - F.u)

@[expose] def S : ℕ → ℝ
  | 0 => F.σ
  | k+1 =>
    let w := S k
    F.a+(w+F.x-1)/F.len (if k = 0 then F.headRatio d θ else (2-w)/d-1)

@[expose] def T (k : ℕ) :=
  if k = 0 then F.headRatio d θ else (2-F.S d θ k)/d-1

@[expose] def Q : ℕ → ℝ
  | 0 => 1
  | k+1 => Q k * F.len (F.T d θ k)

@[expose] def endRatio (n : ℕ) := 1+(F.T d θ n-1)/F.S d θ n

/-- A shorter first jump uses all the available time. -/
@[expose] def factor := if θ = 1 then F.ell else 1

end Family

structure Drive (F : Family) (d c θ : ℝ) (n : ℕ) : Prop where
  family : F = first ∨ F = second
  index : 1 ≤ n
  fraction : θ ∈ Ioc 0 1
  lo : F.low < d
  hi : d < F.D
  beyond : F.z < F.T d θ n
  within : F.T d θ n ≤ F.z+1/40
  value_c : c = (F.T d θ n-F.z)/F.endRatio d θ n
  start : F.Q d θ n ≤ F.g/c
  stop : F.g/c ≤ F.factor θ * F.Q d θ n
  room : F.g/c < F.endRatio d θ n * F.Q d θ n

@[expose] def Interpolation : Prop :=
  ∀ (F : Family) (d c θ : ℝ) (n : ℕ), Drive F d c θ n →
    (F.E c).Nonempty ∧ dimH (F.E c) = ENNReal.ofReal d ∧
    ∀ l r : ℝ, l < r → (F.E c ∩ Ioo l r).Nonempty ∧
      dimH (F.E c ∩ Ioo l r) = ENNReal.ofReal d

end Sumsets.Spectra.Three
