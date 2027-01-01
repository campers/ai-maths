module

public import SpectrumBinaryDistinct
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! A square of norm one half doubles the denominator of the valuation. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Binary
open Polynomial IntermediateField

variable {x y z t u v : A} {r s : ℝ} {k n m : ℕ}


variable {c : ℚ}

@[expose] def discr (c : ℚ) (z : A) (n : ℕ) : A :=
  (15-z)*(left z n/right z n)-(z-3+2*c)

theorem Radius.discr_sq (h : Radius z (2^k)) (he : aeval z (P c (2*2^k)) = 0) :
    discr c z (2*2^k)^2 = (z-3+2*c)^2-4*c*(15-z) := by
  let j := right z (2*2^k)
  have hj : j ≠ 0 := norm_pos_iff.mp (by dsimp only [j]; rw [h.right_eq]; positivity)
  rw [value] at he
  rw [discr]
  apply mul_right_cancel₀ (pow_ne_zero 2 hj)
  change ((15-z)*(left z (2*2^k)/j)-(z-3+2*c))^2*j^2 = _
  rw [← mul_pow,sub_mul,mul_assoc,div_mul_cancel₀ _ hj]
  dsimp only [j]
  linear_combination (15-z)*he

theorem Radius.discr_norm (h : Radius z (2^k)) (g : Good c) (he : aeval z (P c (2*2^k)) = 0) :
    ‖discr c z (2*2^k)‖^2 = 1/2 := by
  have hb : ‖4*(c:A)*(15-z)‖ = 1/2 := by rw [norm_mul,g.constant,fifteen h.lt,mul_one]
  rw [← norm_pow,h.discr_sq he,skip' (by rw [norm_pow,hb]; exact g.tiny h),hb]

theorem Radius.quotient (h : Radius z (2^k)) (g : Good c) (he : aeval z (P c (2*2^k)) = 0) :
    ‖z/discr c z (2*2^k)‖^(2*(2*2^k-1)) = 1/2 := by
  have hp := h.size
  rw [norm_div,div_pow,pow_mul',pow_mul,h.eq,h.discr_norm g he,← pow_mul',
    div_eq_iff (by positivity),← pow_succ' (1/2:ℝ),
    show 2*2^k-1+1 = 2*2^k by omega]

theorem discr_mem (c : ℚ) (z : A) (n : ℕ) : discr c z n ∈ ℚ⟮z⟯ := by
  have hq : left z n/right z n ∈ ℚ⟮z⟯ := by
    exact (mem_adjoin_simple_iff ℚ _).mpr ⟨G 587 1276 n,J 587 1276 n,rfl⟩
  have hz := mem_adjoin_simple_self ℚ z
  have hc : (c:A) ∈ ℚ⟮z⟯ := by simp
  exact sub_mem (mul_mem (sub_mem (ofNat_mem _ 15) hz) hq)
    (add_mem (sub_mem hz (ofNat_mem _ 3)) (mul_mem (ofNat_mem _ 2) hc))

end Sumsets.Spectra.IntegerFamily.Binary
