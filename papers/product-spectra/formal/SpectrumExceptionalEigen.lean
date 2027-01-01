module

public import SpectrumArbitraryCost

/-! Repeated eigenvalues and simultaneous vanishing of the two coefficients. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.AllRoots
open Polynomial Height

variable {K : Type*} [Field K] [CharZero K] [AdmissibleAbsValues K]
variable {N m : ℕ} {a b r c : ℚ} {s x y z : K}

theorem repeated (hp : x+x = z) (hq : x*x = 14-2*z) :
    logHeight₁ z ≤ 5417*wt K := by
  have he : 1*z^2 = (-8)*z+56 := by
    rw [← hp] at hq ⊢
    linear_combination 4*hq
  have ht := quadraticH one_ne_zero he
  rw [logHeight₁_one,logHeight₁_neg] at ht
  have hu := small_height K 8
  have hv := small_height K 56
  norm_num at hu hv
  linarith only [ht,hu,hv,wt_nonneg K]

theorem stationary (hi : initial (587:K) 1276 s = 0)
    (hf : following (587:K) 1276 z s = 0) : logHeight₁ z ≤ 5417*wt K := by
  have hs : s = 587/638 := by
    unfold initial at hi
    linear_combination hi/1276
  have hz : z = 588743/121509 := by
    rw [following,hs] at hf
    linear_combination (638/1093581)*hf
  have hu := bits K 588743 20 (by norm_num) (by norm_num)
  have hv := bits K 121509 17 (by norm_num) (by norm_num)
  norm_num at hu hv
  rw [hz]
  exact (divH _ _).trans (by linarith only [hu,hv,wt_nonneg K])

theorem both_zero (hb : branches a b r c m) (hc : 0 < c) (hne : x ≠ y)
    (hp : x+y = z) (hq : x*y = 14-2*z) (hv : form a b z s m = 2*r)
    (hy : coef (a:K) b z s y = 0) (hx : coef (a:K) b z s x = 0) :
    logHeight₁ z ≤ 5417*wt K := by
  have hi : initial (a:K) b s = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    rw [mul_zero,sub_mul]
    exact sub_eq_zero.mpr ((sub_eq_zero.mp hx).symm.trans (sub_eq_zero.mp hy))
  have hf : following (a:K) b z s = 0 := by simpa [coef,hi] using hx
  rcases hb with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · apply stationary (s:=s)
    · simpa using hi
    simpa using hf
  have hr : (shift c m:K) ≠ 0 := by
    have h : 0 < shift c m := by unfold shift; positivity
    exact_mod_cast h.ne'
  have h := spectral_identity 1 8 s hp hq m
  rw [hv,hx,hy,zero_mul,zero_mul,sub_zero] at h
  exact False.elim (mul_ne_zero (sub_ne_zero.mpr hne) (mul_ne_zero (by norm_num) hr) h)

end Sumsets.Spectra.IntegerFamily.AllRoots
