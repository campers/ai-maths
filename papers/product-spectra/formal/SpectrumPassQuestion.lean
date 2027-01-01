module

public import SpectrumTestQuestion

/-! Lemma 7. Two fixed triples of arguments, with the third value given by (16). -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Three
open Sumsets.Spectra.Many Sumsets.Spectra.Many.Data


structure Family where
  W : ℝ
  x : ℝ
  z : ℝ
  a : ℝ
  b : ℝ
  σ : ℝ
  g : ℝ
  u : ℝ

namespace Family

@[expose] def first : Family := ⟨5/2, 1, 9/4, 1/2, 1/30, 53/60, 1/60, 99/46⟩

@[expose] def second : Family := ⟨6, 3, 5, 1/4, 1/116, 587/638, 1/232, 777/190⟩

variable (F : Family)

@[expose] def y := F.x+1
@[expose] def D := (2-F.σ)/(1+F.u)
@[expose] def low := (2-F.σ)/(1+F.z)
@[expose] def len (t : ℝ) := (t-F.x)/F.a
@[expose] def ell := F.len F.u

@[expose] def s (d : ℝ) : ℕ → ℝ
  | 0 => F.σ
  | k+1 => F.a+(s d k+F.x-1)/F.len ((2-s d k)/d-1)

@[expose] def t (d : ℝ) (k : ℕ) := (2-F.s d k)/d-1

@[expose] def P (d : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => P d k * F.len (F.t d k)

@[expose] def R (d : ℝ) (n : ℕ) := 1+(F.t d n-1)/F.s d n

@[expose] def E (c : ℝ) := {v ∈ Exact (1+F.W) |
  f v F.x = F.a ∧ f v F.y = F.b ∧ f v F.z = c}

end Family

structure Window (F : Family) (d c : ℝ) (n : ℕ) : Prop where
  family : F = Family.first ∨ F = Family.second
  index : 1 ≤ n
  lo : F.low < d
  hi : d < F.D
  beyond : F.z < F.t d n
  within : F.t d n ≤ F.z+1/40
  value_c : c = (F.t d n-F.z)/F.R d n
  start : F.P d n ≤ F.g/c
  stop : F.g/c ≤ F.ell * F.P d n
  room : F.g/c < F.R d n * F.P d n

@[expose] def Criterion : Prop :=
  ∀ (F : Family) (d c : ℝ) (n : ℕ), Window F d c n →
    (F.E c).Nonempty ∧ dimH (F.E c) = ENNReal.ofReal d

end Sumsets.Spectra.Three
