module

public import SpectrumBinaryColumns

/-! The valuations of the last parameter and the coefficients on the chosen progression. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Binary
open Polynomial

variable {x y z t u v : A} {r s : ℝ} {k n m : ℕ}


/-- Conditions on c when N-6 is eight times an odd integer. -/
structure Good (c : ℚ) : Prop where
  constant : ‖4*(c:A)‖ = 1/2
  linear : ‖2*(c:A)-3‖ ≤ 1/2

theorem progression (i : ℕ) : Good (36/((8:ℚ)*(2*i+1))) := by
  let p : A := 2*(i:A)+1
  have hn : ‖p‖ = 1 := unit i
  have hp : p ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; norm_num)
  constructor
  · push_cast
    change ‖4*((36:A)/(8*p))‖ = _
    rw [show 4*((36:A)/(8*p)) = 2*9/p by field_simp;ring,norm_div,norm_mul,hn,two]
    have h := unit 4
    norm_num at h
    rw [h]
    norm_num
  push_cast
  change ‖2*((36:A)/(8*p))-3‖ ≤ _
  rw [show 2*((36:A)/(8*p))-3 = 6*(1-i)/p by
    field_simp
    unfold p
    ring,norm_div,norm_mul,hn,div_one]
  have ha := half 3
  norm_num at ha
  have hb := sub_le (norm_one (α:=A)).le (nat_le i)
  exact (mul_le_of_le_one_right (norm_nonneg _) hb).trans ha

variable {c : ℚ}

theorem fifteen (h : ‖z‖ < 1) : ‖15-z‖ = 1 := by
  have ht := unit 7
  norm_num at ht
  exact (skip (h.trans_eq ht.symm)).trans ht

theorem Good.middle (g : Good c) (h : ‖z‖ < 1) : ‖z-3+2*(c:A)‖ < 1 := by
  rw [show z-3+2*(c:A) = z+(2*c-3) by ring]
  exact add_lt h (g.linear.trans_lt (by norm_num))

theorem Good.tiny (g : Good c) (h : Radius z m) : ‖z-3+2*(c:A)‖^2 < 1/2 := by
  rw [show z-3+2*(c:A) = z+(2*c-3) by ring]
  apply lt_of_le_of_lt (pow_le_pow_left₀ (norm_nonneg _) (ultra _ _) _)
  rcases max_choice ‖z‖ ‖2*(c:A)-3‖ with he|he
  · rw [he]; exact h.square
  rw [he]
  exact (pow_le_pow_left₀ (norm_nonneg _) g.linear 2).trans_lt (by norm_num)

@[expose] def P (c : ℚ) (n : ℕ) : ℚ[X] := equation 587 1276 0 c n

theorem value (z : A) (c : ℚ) (n : ℕ) :
    aeval z (P c n) = (15-z)*left z n^2 - 2*(z-3+2*c)*left z n*right z n +
      4*c*right z n^2 := by
  simp [P,equation,left,right]
  ring

end Sumsets.Spectra.IntegerFamily.Binary
