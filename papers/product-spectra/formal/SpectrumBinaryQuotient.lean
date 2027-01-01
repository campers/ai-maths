module

public import SpectrumBinaryBothRoots

/-! The quotient at the 2-adic root supplies a second independent direction in all three cases. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Binary
open Polynomial IntermediateField

variable {x y z a b c t u v : A} {n m k : ℕ} {p q r d : ℚ}

theorem quotient (h : aeval z (equation p q r d n) = 0) (hj : R p q z n ≠ 0) :
    ∃ w : A, w ∈ ℚ⟮z⟯ ∧ (15-z)*w^2+(6-2*z-4*d)*w+4*d = 0 := by
  let j := R p q z n
  have hj' : j ≠ 0 := hj
  refine ⟨(L p q z n+r)/j,?_,?_⟩
  · apply (mem_adjoin_simple_iff ℚ _).mpr
    refine ⟨G p q n+C r,J p q n,?_⟩
    simp [L,j,R]
  rw [evaluate,F] at h
  apply mul_right_cancel₀ (pow_ne_zero 2 hj')
  rw [zero_mul,add_mul,add_mul,mul_assoc,← mul_pow,div_mul_cancel₀ _ hj',
    mul_assoc,pow_two j,← mul_assoc _ j j,div_mul_cancel₀ _ hj',← mul_assoc]
  simpa only [j,pow_two] using h

theorem unit_quadratic (h : ‖z‖ < 1) (hc : Close c 1)
    (he : (15-z)*x^2+(6-2*z-4*c)*x+4*c = 0) : Outside (x/2) := by
  have h₁ : Close (3-z-2*c) 1 := by
    have h₀ := odd_close 1
    norm_num at h₀
    refine (h₀.remove (by rwa [norm_one])).remove ?_
    rw [norm_one,norm_mul,hc.eq,norm_one,two,mul_one]
    norm_num
  apply outside (y:=x/2) (odd_fifteen h) h₁ hc
  linear_combination he / 4

theorem high_quadratic (h : ‖z‖ < 1) (hc : Close c 1)
    (he : (15-z)*x^2+(6-2*z-c)*x+c = 0) : Outside x := by
  have h₁ : Close (6-2*z-c) 1 := by
    rw [sub_eq_neg_add]
    exact (neg_close hc).plus (by rw [norm_one];exact six h)
  exact outside (odd_fifteen h) h₁ hc he

theorem Radius.middle_square (h : Radius z m) (g : Good d)
    (he : (15-z)*x^2+(6-2*z-4*d)*x+4*d = 0) :
    ‖(15-z)*x-(z-3+2*d)‖^2 = 1/2 := by
  have hq : ((15-z)*x-(z-3+2*d))^2 = (z-3+2*d)^2-4*d*(15-z) := by
    linear_combination (15-z)*he
  have hc : ‖4*(d:A)*(15-z)‖ = 1/2 := by rw [norm_mul,g.constant,fifteen h.lt,mul_one]
  rw [← norm_pow,hq,skip' (by rw [norm_pow,hc];exact g.tiny h),hc]

theorem Radius.middle_degree (h : Radius z m) (g : Good d) (hz : IsIntegral ℚ z)
    (hx : x ∈ ℚ⟮z⟯) (he : (15-z)*x^2+(6-2*z-4*d)*x+4*d = 0) :
    2*(2*m-1) ≤ (minpoly ℚ z).natDegree := by
  let y : A := (15-z)*x-(z-3+2*d)
  have hs := mem_adjoin_simple_self ℚ z
  have ht : y ∈ ℚ⟮z⟯ := sub_mem (mul_mem (sub_mem (ofNat_mem _ 15) hs) hx)
    (add_mem (sub_mem hs (ofNat_mem _ 3)) (mul_mem (ofNat_mem _ 2) (by simp)))
  have hm := h.size
  apply degree_from_norm hz (div_mem hs ht)
  have hy : ‖y‖^2 = 1/2 := h.middle_square g he
  rw [norm_div,div_pow,pow_mul',pow_mul,h.eq,hy,← pow_mul',
    div_eq_iff (by positivity),← pow_succ' (1/2:ℝ),show 2*m-1+1 = 2*m by omega]

end Sumsets.Spectra.IntegerFamily.Binary
