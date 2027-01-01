module

public import SpectrumExceptionalEigen

/-! The same absolute height bound for every root at every index from 82 onwards. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.AllRoots
open Polynomial Height

variable {K : Type*} [Field K] [CharZero K] [AdmissibleAbsValues K]
variable {N m : ℕ} {a b r c : ℚ} {s x y z : K}

theorem asymmetric (hm : 82 ≤ m) (hb : branches a b r c m)
    (hi : logHeight₁ (c:K) ≤ 32*m*wt K) (hn : 15-z ≠ 0)
    {c' : K} (hc : logHeight₁ c' ≤ logHeight₁ (c:K))
    (ht : (15-z)*s^2-4*(z-3+2*c')*s+16*c' = 0)
    (hv : form a b z s m = 2*r)
    (hp : x+y = z) (hq : x*y = 14-2*z) (hA : coef (a:K) b z s y ≠ 0) :
    logHeight₁ z ≤ 5417*wt K := by
  obtain ⟨ha,hb,hr⟩ := branch_bound (by omega) hb hi
  have he : coef (a:K) b z s y*x^m-coef (a:K) b z s x*y^m = 2*r*(x-y) := by
    rw [← spectral_identity a b s hp hq,hv,mul_comm]
  have hf : (x+2)*(y+2) = 18 := by linear_combination 2*hp+hq
  have hy := balance_height ha hb hn ht hf hp hA he
  have hd := absorb_height hm (wt_nonneg K) (t:=logHeight₁ y)
    (by linarith only [hy,hr,hc,hi])
  rw [← hp]
  linarith only [hd,adjacent_height hf,addH x y]

/-- The absolute height bound applies even to non-real roots. -/
theorem all_large (h : rangeOf N m) (hm : 82 ≤ m) (hc : c = 36/((N:ℚ)-6))
    (hb : branches a b r c m) (hp : x+y = z) (hq : x*y = 14-2*z)
    (he : aeval z (equation a b r c m) = 0) : logHeight₁ z ≤ 5417*wt K := by
  by_cases hn : 15-z = 0
  · rw [← sub_eq_zero.mp hn]
    have h₁ := small_height K 15
    norm_num at h₁
    linarith only [h₁,wt_nonneg K]
  obtain ⟨s,c',hv,ht,hl⟩ := terminal hn he
  have hi := input_bound h.2.1 hc (log_upper h) K
  by_cases h₁ : coef (a:K) b z s y = 0
  · by_cases h₂ : coef (a:K) b z s x = 0
    · by_cases hxy : x = y
      · subst y; exact repeated hp hq
      exact both_zero hb (h.cap hc).1 hxy hp hq hv h₁ h₂
    exact asymmetric hm hb hi hn hl ht hv ((add_comm _ _).trans hp)
      ((mul_comm _ _).trans hq) h₂
  exact asymmetric hm hb hi hn hl ht hv hp hq h₁

end Sumsets.Spectra.IntegerFamily.AllRoots
