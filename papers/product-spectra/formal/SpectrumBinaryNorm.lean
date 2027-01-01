module

public import SpectrumColumnTop
public import Mathlib.NumberTheory.Padics.Complex

/-! Basic norm identities at the prime two. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Binary
open Polynomial


/-- Algebraic closure of the field of 2-adic numbers, with its extended norm. -/
abbrev A := PadicAlgCl 2

theorem ultra : IsNonarchimedean (norm : A → ℝ) := PadicAlgCl.isNonarchimedean 2

variable {x y z : A} {r : ℝ}

theorem add_lt (hx : ‖x‖ < r) (hy : ‖y‖ < r) : ‖x+y‖ < r :=
  lt_of_le_of_lt (ultra x y) (max_lt hx hy)

theorem sub_lt (hx : ‖x‖ < r) (hy : ‖y‖ < r) : ‖x-y‖ < r := by
  rw [sub_eq_add_neg]
  exact add_lt hx (by rwa [norm_neg])

theorem sub_le (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x-y‖ ≤ r := by
  rw [sub_eq_add_neg]
  exact (ultra x _).trans (max_le hx (by rwa [norm_neg]))

theorem skip (h : ‖y‖ < ‖x‖) : ‖x-y‖ = ‖x‖ := by
  rw [sub_eq_add_neg]
  exact ultra.add_eq_left_of_lt norm_neg (by rwa [norm_neg])

theorem skip' (h : ‖x‖ < ‖y‖) : ‖x-y‖ = ‖y‖ := by
  rw [norm_sub_rev,skip h]

theorem nat_le (n : ℕ) : ‖(n : A)‖ ≤ 1 :=
  ultra.apply_natCast_le_one (by simp) (norm_one)

theorem two : ‖(2:A)‖ = 1/2 := by
  have he := PadicAlgCl.norm_extends 2 (2:ℚ_[2])
  have ht := Padic.norm_p (p:=2)
  norm_num at ht
  rw [map_ofNat,ht] at he
  exact he

theorem unit (n : ℕ) : ‖2*(n:A)+1‖ = 1 := by
  have he : ‖2*(n:A)‖ < ‖(1:A)‖ := by
    rw [norm_mul,two,norm_one]
    linarith only [nat_le n]
  rw [ultra.add_eq_right_of_lt norm_neg he,norm_one]

theorem half (n : ℕ) : ‖2*(n:A)‖ ≤ 1/2 := by
  rw [norm_mul,two]
  exact mul_le_of_le_one_right (by norm_num) (nat_le n)

theorem fourteen : ‖(14:A)‖ = 1/2 := by
  rw [show (14:A) = 2*(2*3+1) by norm_num,norm_mul,two]
  have h := unit 3
  simp only [Nat.cast_ofNat] at h
  rw [h,mul_one]

theorem rational_scale {q : ℚ} (h : q ≠ 0) : ∃ k : ℤ, ‖(q:A)‖ = (2:ℝ)^k := by
  have hq : (q:ℚ_[2]) ≠ 0 := by exact_mod_cast h
  have ht := Padic.norm_eq_zpow_neg_valuation hq
  refine ⟨-(q:ℚ_[2]).valuation,?_⟩
  have he := PadicAlgCl.norm_extends 2 (q:ℚ_[2])
  rw [map_ratCast,ht,Nat.cast_ofNat] at he
  exact he

end Sumsets.Spectra.IntegerFamily.Binary
