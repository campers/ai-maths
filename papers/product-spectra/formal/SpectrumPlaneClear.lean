module

public import SpectrumPlaneMaps
public import SpectrumColumnTop

/-! Clearing denominators in each branch. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Distribution
open Polynomial

theorem grow_Q (a b : ℚ) (m : ℕ) : grow (C a) (C b) (X : ℚ[X]) m = column a b m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [grow,column,ih,map_ofNat]

theorem off (m : ℕ) : (offset m:ℚ[X]) = C (offset m) := by
  simp [offset,map_ofNat]

theorem line_clear {t c g j z : ℚ[X]} (ht : t*c = 36) :
    line z t g j = t*((15-z)*g*g-2*(z+(-3+2*c))*g*j+4*c*j*j) := by
  unfold line coeff₀
  linear_combination (4*g*j-4*j^2)*ht

theorem conic_clear {t c g j z r e : ℚ[X]} (ht : t*c = 36)
    (he : 11*t*e=36*r) :
    conic z t g j r = (11*t)^2*((15-z)*(g+e)*(g+e) -
       2*(z+(-3+2*c))*(g+e)*j+4*c*j*j) := by
  have h : 11*t*(g+e) = 11*t*g+36*r := by rw [mul_add,he]
  calc
    conic z t g j r =
      (15-z)*(11*t*(g+e))^2 - 2*(11*t*(z-3)+2*11*(t*c))*(11*t*(g+e))*j +
        4*11*(t*c)*(11*t)*j*j := by
          rw [h,ht]
          unfold conic coeff₀ coeff₁ coeff₂
          ring
    _ = _ := by ring

end Sumsets.Spectra.IntegerFamily.Distribution
