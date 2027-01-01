module

public import SpectrumEigenPowers

/-! Either the initial cost is strictly smaller or the transition constant is nonzero. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {N m : ℕ} {a b r c : ℚ} {s x y z : ℝ}


theorem Root.first_or_shift (H : Root N m a b r c s) :
    initial (a:ℝ) b s ≠ 0 ∨ (r:ℝ) ≠ 0 := by
  rcases H.branch with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · left
    have h : s < 587/638 := H.cost
    norm_num [initial]
    linarith only [h]
  right
  have hc : 0 < c := H.cap.1
  have h : 0 < shift c m := by unfold shift; positivity
  exact_mod_cast h.ne'

@[expose] def Eigen (a b : ℚ) (s z x y : ℝ) : Prop :=
  x+y = z ∧ x*y = 14-2*z ∧ coef (a:ℝ) b z s y ≠ 0

theorem Root.choose_eigen (H : Root N m a b r c s) :
    ∃ x y : ℝ, Eigen a b s (variableZ (dim N)) x y := by
  obtain ⟨x,y,hne,hp,hq⟩ := real_eigen (var_bounds H.rate).1
  let z := variableZ (dim N)
  by_cases hy : coef (a:ℝ) b z s y ≠ 0
  · exact ⟨x,y,hp,hq,hy⟩
  have hy' := not_not.mp hy
  refine ⟨y,x,(add_comm _ _).trans hp,(mul_comm _ _).trans hq,?_⟩
  intro hx
  have hi : initial (a:ℝ) b s = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    rw [mul_zero,sub_mul]
    exact sub_eq_zero.mpr ((sub_eq_zero.mp hx).symm.trans (sub_eq_zero.mp hy'))
  have hr := H.first_or_shift.resolve_left (not_not.mpr hi)
  have hh := spectral_identity a b s hp hq m
  rw [H.value,hx,show coef (a:ℝ) b (variableZ (dim N)) s y = 0 from hy',
    zero_mul,zero_mul,sub_zero] at hh
  exact mul_ne_zero (sub_ne_zero.mpr hne) (mul_ne_zero (by norm_num) hr) hh

theorem Root.relation (H : Root N m a b r c s)
    (h : Eigen a b s (variableZ (dim N)) x y) :
    coef (a:ℝ) b (variableZ (dim N)) s y*x^m -
        coef (a:ℝ) b (variableZ (dim N)) s x*y^m = 2*r*(x-y) := by
  rw [← spectral_identity a b s h.1 h.2.1,H.value,mul_comm]

end Sumsets.Spectra.IntegerFamily
