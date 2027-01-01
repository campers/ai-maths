module

public import SpectrumGapHeight

/-! The column recurrence as two geometric progressions. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {N m : ℕ} {a b r c : ℚ} {s x y z : ℝ}

open Polynomial

theorem real_eigen (hz : 9/2 < z) :
    ∃ x y : ℝ, x ≠ y ∧ x+y = z ∧ x*y = 14-2*z := by
  let w := z^2+8*z-56
  have hw : 0 < w := by unfold w; nlinarith only [hz,sq_nonneg (z-9/2)]
  refine ⟨(z+√w)/2,(z-√w)/2,?_,by ring,?_⟩
  · linarith only [Real.sqrt_pos_of_pos hw]
  have he := Real.sq_sqrt hw.le
  unfold w at *
  linarith only [he]

variable {F : Type*} [Field F] [CharZero F]

theorem form_one (a b : ℚ) (z s : F) :
    form a b z s 1 = following (a:F) b z s := by
  simp [form_succ,following,G,J,column]

theorem form_rec (a b : ℚ) (z s : F) (m : ℕ) :
    form a b z s (m+2) = z*form a b z s (m+1)-(14-2*z)*form a b z s m := by
  rw [form_succ,form_succ]
  simp only [form,J_next,G_next,map_mul,map_sub,map_add,aeval_X,aeval_C,map_one]
  norm_num
  ring

theorem spectral_identity (a b : ℚ) {x y z : F} (s : F) (hp : x+y = z) (hq : x*y = 14-2*z)
    (m : ℕ) : (x-y)*form a b z s m =
    coef (a:F) b z s y*x^m - coef (a:F) b z s x*y^m := by
  induction m using Nat.twoStepInduction with
  | zero =>
    simp only [form_zero,pow_zero,coef,initial]
    ring
  | one =>
    simp only [form_one,pow_one,coef]
    ring
  | more m h₀ h₁ =>
    rw [form_rec,mul_sub,mul_left_comm (x-y) z,mul_left_comm (x-y) (14-2*z),h₀,h₁,
      ← hq,← hp]
    simp only [pow_succ]
    ring

end Sumsets.Spectra.IntegerFamily
