module

public import SpectrumQuadraticQuestion

/-! Clear the positive denominators in (14) and (16) at index one. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Degrees
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Polynomial

variable {F : Three.Family} {d c : ℝ}


@[expose] def A (F : Three.Family) := F.a*(2-F.σ)
@[expose] def U (F : Three.Family) (d : ℝ) := 2-F.σ-(1+F.x)*d
@[expose] def V (F : Three.Family) (d : ℝ) := 2*U F d-A F*(1-d)

/-- All tests of the one-step window except the dimension equation are affine in d. -/
structure Limits (F : Three.Family) (d c : ℝ) : Prop where
  family : F = first ∨ F = second
  lo : F.low < d
  hi : d < F.D
  cp : 0 < c
  positive : 0 < U F d
  room : d*A F*F.ell < V F d
  beyond : c*V F d ≤ d*A F/40
  early : c*U F d ≤ F.g*(d*F.a)
  late : F.g*(d*F.a) ≤ c*F.ell*U F d

namespace Limits

variable (H : Limits F d c)
include H

theorem basic : 0 < F.a ∧ 0 < A F ∧ 1 < F.ell ∧ 0 < d ∧ d < 1 := by
  have h₁ := H.lo
  have h₂ := H.hi
  unfold Three.Family.low at h₁
  unfold Three.Family.D at h₂
  rcases H.family with rfl|rfl <;>
    norm_num [first,second,A,ell,len] at h₁ h₂ ⊢ <;> constructor <;> linarith only [h₁,h₂]

theorem dp : 0 < d := H.basic.2.2.2.1
theorem wp : 0 < d*F.a := mul_pos H.dp H.basic.1
theorem ap : 0 < d*A F := mul_pos H.dp H.basic.2.1

theorem time : F.P d 1 * (d*F.a) = U F d := by
  have h := H.dp
  have h' := H.basic.1
  simp only [P,t,s,one_mul,len,U]
  field_simp
  ring

theorem cost : F.s d 1 * U F d = A F * (1-d) := by
  have hp := H.positive
  rw [← H.time] at hp
  have ht := H.time
  have h : F.s d 1 = F.a+(F.σ+F.x-1)/F.P d 1 := by simp [P,t,s]
  have he : (F.s d 1 - F.a)*U F d = (F.σ+F.x-1)*(d*F.a) := by
    have hh := pos_of_mul_pos_left hp H.wp.le
    rw [h,add_sub_cancel_left,← ht,← mul_assoc,div_mul_cancel₀ _ hh.ne']
  unfold A
  unfold U at *
  linarith only [he]

theorem terminal : (1+F.t d 1)*(d*U F d) = V F d := by
  rw [t,add_sub_cancel,← mul_assoc,div_mul_cancel₀ _ H.dp.ne',V]
  linarith only [H.cost]

theorem stretch : F.R d 1*(d*A F) = V F d := by
  have hu := H.basic.2.2.2.2
  have hc := H.cost
  have hs := pos_of_mul_pos_left (hc.symm ▸ mul_pos H.basic.2.1 (sub_pos.mpr hu)) H.positive.le
  have hb : F.R d 1 * F.s d 1 = F.s d 1 + F.t d 1 - 1 := by
    rw [R,add_mul,one_mul,div_mul_cancel₀ _ hs.ne']
    ring
  apply mul_right_cancel₀ (sub_pos.mpr hu).ne'
  calc
    _ = (F.R d 1 * F.s d 1)*(d*U F d) := by
      rw [mul_assoc, mul_assoc d, ← hc]
      ring
    _ = V F d * (1-d) := by
      rw [hb]
      have ht := H.terminal
      unfold V at *
      linarith only [ht,congrArg (d * ·) hc]

end Limits

end Sumsets.Spectra.Degrees
