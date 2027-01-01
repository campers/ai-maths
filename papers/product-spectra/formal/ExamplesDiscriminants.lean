module

public import ExamplesTable
public import ExamplesSquares
public import SpectrumException
public import Mathlib.Data.Rat.Lemmas

/-! For a degree drop at the first index the quadratic discriminant is a square.
A rational square that is a natural number has an integral square root. -/

public section
open Polynomial
namespace Sumsets.Spectra.IntegerFamily.Intervals

theorem rational_root {N : ℕ} {a b r : ℚ} (h : equationAt N 1 a b r)
    (h₁ : exponent N = 1) :
    ∃ z : ℚ, (equation a b r (36/((N:ℚ)-6)) 1).eval z = 0 := by
  let z := variableZ (dim N)
  obtain ⟨t,ht⟩ := minpoly.natDegree_eq_one_iff.mp h₁
  let q := 7-8*(t/(1-t))
  change (t:ℝ) = dim N at ht
  have hz : (q:ℝ) = z := by simp [q,z,variableZ,ht]
  have hp := h.2.1
  rw [← show (q:ℝ) = variableZ (dim N) from hz] at hp
  use q
  exact isRoot_of_aeval_algebraMap_eq_zero (S:=ℝ) hp

theorem disc_square {A B C g z : ℚ} {f : ℕ}
    (hg : g ≠ 0) (hd : B^2-4*A*C = g^2*f) (he : A*z^2+B*z+C = 0) :
    IsSquare f := by
  apply Rat.isSquare_natCast_iff.mp
  refine ⟨(2*A*z+B)/g,?_⟩
  rw [div_mul_div_comm,eq_div_iff (mul_ne_zero hg hg)]
  linear_combination -hd - 4*A*he

theorem left_square {N : ℕ} (hN : 66822 ≤ N)
    (h : equationAt N 1 587 1276 0) (h₁ : exponent N = 1) :
    IsSquare (leftDisc (N-66822)) := by
  obtain ⟨z,hz⟩ := rational_root h h₁
  apply disc_square (A:=515194020-2567214*(N:ℚ))
    (B:=17601883*(N:ℚ)-4330090482) (C:=9053782794-24004071*(N:ℚ))
    (z:=z) (g:=689) (by norm_num)
  · rw [leftDisc]
    push_cast [Nat.cast_sub hN]
    ring
  have hd : (N:ℚ)-6 ≠ 0 := (sub_pos.mpr (by exact_mod_cast (by omega : 6 < N))).ne'
  norm_num [equation,G,J,column] at hz
  field_simp at hz
  linarith only [hz]

theorem right_square {N : ℕ} (hN : 197044 ≤ N)
    (h : equationAt N 1 1 8 (shift (36/((N:ℚ)-6)) 1)) (h₁ : exponent N = 1) :
    IsSquare (rightDisc (N-197044)) := by
  obtain ⟨z,hz⟩ := rational_root h h₁
  apply disc_square (A:=-15246*(N:ℚ)^2-3397948488*N+20388239784)
    (B:=51667*(N:ℚ)^2+10194715212*N-295094508302196)
    (C:=53361*(N:ℚ)^2+31730133204*N+4421828557732644)
    (z:=z) (g:=77*(N:ℚ)+17168946) (by positivity)
  · rw [rightDisc]
    push_cast [Nat.cast_sub hN]
    ring
  have hd : (N:ℚ)-6 ≠ 0 := (sub_pos.mpr (by exact_mod_cast (by omega : 6 < N))).ne'
  norm_num [equation,G,J,column,shift] at hz
  field_simp at hz
  linarith only [hz]

end Sumsets.Spectra.IntegerFamily.Intervals
