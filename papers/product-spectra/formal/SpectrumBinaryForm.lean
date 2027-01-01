module

public import SpectrumBinaryScaled

/-! The drop test for a scaled pair, with no separation into valuation cases. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Binary
open Polynomial IntermediateField

variable {x y z a b c t u v : A} {n m k : ℕ} {p q r d : ℚ}

/-- The coefficient c in this quadratic denotes 4 times the parameter in (25). -/
@[expose] def F (z c x y : A) := (15-z)*x^2+(6-2*z-c)*x*y+c*y^2

theorem evaluate (z : A) (p q r d : ℚ) (n : ℕ) :
    aeval z (equation p q r d n) = F z (4*d) (L p q z n+r) (R p q z n) := by
  simp [equation,L,R,F]
  ring

theorem six (h : ‖z‖ < 1) : ‖6-2*z‖ < 1 := by
  have hu := half 3
  norm_num at hu
  exact sub_lt (hu.trans_lt (by norm_num)) (times_tiny (by rw [two]; norm_num) h)

theorem middle (h : ‖z‖ < 1) (hc : ‖c‖ ≤ 1) : ‖6-2*z-c‖ ≤ 1 :=
  sub_le (six h).le hc

theorem value_origin {s : ℝ} (hc : ‖c‖ ≤ 1) (hx : ‖x‖ = s) (hy : ‖y‖ < s) :
    ‖F 0 c x y‖ = s^2 := by
  have hs := (norm_nonneg _).trans_lt hy
  have h₁ : ‖((15:A)-0)*x^2‖ = s^2 := by rw [norm_mul,fifteen (by simp),norm_pow,hx,one_mul]
  have h₂ : ‖(6-2*(0:A)-c)*x*y‖ < s^2 := by
    rw [norm_mul,norm_mul,hx,pow_two]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left hs.le (middle (by simp) hc)) (norm_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_left hy hs)
  have h₃ : ‖c*y^2‖ < s^2 := by
    rw [norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) hc).trans_lt
    rw [norm_pow]
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hs.le (by decide : 2 ≠ 0)).2 hy
  rw [F,add_assoc,ultra.add_eq_left_of_lt norm_neg ((add_lt h₂ h₃).trans_eq h₁.symm),h₁]

theorem value_small (hz : ‖z‖ < 1) (hc : ‖c‖ ≤ 1) (he : u^2+(c-2)*u+1 = 0)
    (hx : Reduce x (u-1)) (hy : Reduce y u) : ‖F z c x y‖ < 1 := by
  have a₁ := Reduce.one (odd_fifteen hz)
  have a₂ := (Reduce.zero (six hz)).sub (Reduce.same hc)
  have g := ((a₁.mul hx.sq).add ((a₂.mul hx).mul hy)).add ((Reduce.same hc).mul hy.sq)
  have h : 1*(u-1)^2+(0-c)*(u-1)*u+c*u^2 = 0 := by
    linear_combination he
  rw [h] at g
  simpa [F] using g.err

theorem small_scaled {s : ℝ} (hz : ‖z‖ < 1) (hc : ‖c‖ ≤ 1)
    (he : u^2+(c-2)*u+1 = 0) (ht : ‖t‖ = s) (hp : 0 < s)
    (hx : Reduce (x/t) (u-1)) (hy : Reduce (y/t) u) : ‖F z c x y‖ < s^2 := by
  have hd := value_small hz hc he hx hy
  have hg : F z c (x/t) (y/t) = F z c x y / t^2 := by
    unfold F
    rw [div_pow,div_pow]
    ring
  rwa [hg,norm_div,norm_pow,ht,div_lt_one (by positivity)] at hd

end Sumsets.Spectra.IntegerFamily.Binary
