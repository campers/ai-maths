module

public import SpectrumInitialForms

/-! The constants in the height inequality are independent of the degree of the ambient field. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {K : Type*} [Field K] [Height.AdmissibleAbsValues K]

open Height

theorem balance_height [CharZero K] {a b r c x y z s : K} {m : ℕ}
    (ha : logHeight₁ a ≤ 10*wt K) (hb : logHeight₁ b ≤ 11*wt K)
    (hn : 15-z ≠ 0) (ht : (15-z)*s^2 - 4*(z-3+2*c)*s + 16*c = 0)
    (hp : (x+2)*(y+2) = 18) (hs : x+y = z) (hA : coef (a:K) b z s y ≠ 0)
    (he : coef (a:K) b z s y*x^m - coef (a:K) b z s x*y^m = 2*r*(x-y)) :
    m*logHeight₁ y ≤ (30*m+831)*wt K + 41*logHeight₁ y + 12*logHeight₁ c + logHeight₁ r := by
  rw [sub_eq_add_neg,← neg_mul] at he
  have hf := power_height hp hA he
  rw [logHeight₁_neg] at hf
  have hz : logHeight₁ z ≤ wt K + logHeight₁ x + logHeight₁ y := by
    simpa only [hs] using addH x y
  have hr := logHeight₁_mul_le (2*r) (x-y)
  have h₂ := bits K 2 1 (by norm_num) (by norm_num)
  norm_num at h₂
  linarith only [hf,h₂,hr,logHeight₁_mul_le 2 r,subH x y,adjacent_height hp,hz,cost_height hn ht,
    coefH ha hb z s y,coefH ha hb z s x]

theorem absorb_height {m : ℕ} {w t : ℝ} (hm : 82 ≤ m) (hw : 0 ≤ w)
    (hh : m*t ≤ (30*m+831)*w + 41*t + 12*(32*m*w) + 55*m*w) :
    t ≤ 2696*w := by
  have hm' : (82:ℝ) ≤ m := by exact_mod_cast hm
  have hn := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ m by linarith only [hm']) hw
  by_contra! h
  have hg := mul_lt_mul_of_pos_left h (show 0 < (m:ℝ)-41 by linarith only [hm'])
  linarith only [hh,hg,hn,mul_le_mul_of_nonneg_right hm' hw]

theorem Root.selected_height {N m : ℕ} {a b r c : ℚ} {u : ℝ} (H : Root N m a b r c u)
    [CharZero K] {x y z s : K} (hm : 82 ≤ m)
    (hn : 15-z ≠ 0) (ht : (15-z)*s^2 - 4*(z-3+2*(c:K))*s + 16*c = 0)
    (hp : (x+2)*(y+2) = 18) (hs : x+y = z) (hA : coef (a:K) b z s y ≠ 0)
    (he : coef (a:K) b z s y*x^m - coef (a:K) b z s x*y^m = 2*r*(x-y)) :
    logHeight₁ z ≤ 5417*wt K := by
  obtain ⟨ha,hb,hr⟩ := H.branch_height K
  have hy := balance_height ha hb hn ht hp hs hA he
  have hd := H.input_height K
  have hv := absorb_height hm (wt_nonneg K) (t:=logHeight₁ y) (by linarith only [hy,hr,hd])
  rw [← hs]
  linarith only [hv,adjacent_height hp,addH x y]

end Sumsets.Spectra.IntegerFamily
