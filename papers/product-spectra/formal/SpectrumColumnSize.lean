module

public import SpectrumCoefficient

/-! The first component has degree at most m−1. Multiplication by the recurrence matrix costs at most 32. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Distribution
open MvPolynomial


@[expose] def bound (n : ℕ) := 2^15 * 32^n

theorem bound_next (n : ℕ) : bound (n+1) = 32*bound n := by
  unfold bound
  rw [pow_succ]
  ring

theorem bound_limit (m : ℕ) : 2^18 * (bound m)^2 ≤ 2^(64*(m+1)) := by
  unfold bound
  rw [show (32:ℕ)=2^5 by decide,← pow_mul,← pow_add,← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem size_offset (m : ℕ) : Bound (offset m) 0 (bound m) := by
  have h := ((Bound.nat 4).mul ((Bound.nat 16).pow m)).mul (Bound.nat 7452)
  norm_num only [Nat.cast_ofNat,Nat.mul_zero,Nat.add_zero] at h
  apply h.mono le_rfl
  unfold bound
  rw [mul_right_comm]
  exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)

theorem size_grow {a b z : Plane} (ha : Bound a 0 (bound 0)) (hb : Bound b 0 (bound 0))
    (hz : Bound z 1 1) (m : ℕ) :
    Bound (grow a b z m).1 (m-1) (bound m) ∧ Bound (grow a b z m).2 m (bound m) := by
  induction m with
  | zero => exact ⟨ha,hb⟩
  | succ m ih =>
    obtain ⟨g,j⟩ := ih
    have u := hz.sub (Bound.nat 15)
    have v := hz.add (Bound.nat 1)
    norm_num only [Nat.cast_ofNat,Nat.cast_one] at u v
    simp only [grow,bound_next]
    constructor
    · exact (j.sub g).mono (by omega) (by omega)
    exact ((u.mul g).add (v.mul j)).mono (by omega) (by omega)

end Sumsets.Spectra.IntegerFamily.Distribution
