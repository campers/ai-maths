module

public import SweepSpecialize
public import ExamplesTable
public import SweepFull2
public import SweepShort2
public import SweepFull3
public import SweepShort3
public import SweepFull4
public import SweepShort4
public import SweepFull5
public import SweepShort5

/-! The matrix coefficients in X and the integral equations in Z = 7 − 8X agree up to the factor 8. -/

public section
namespace Sumsets.Spectra.IntegerFamily.Certificates
open Polynomial Distribution Intervals

set_option maxHeartbeats 2500000

theorem formulaFull2 : matchesForm false 2 Full2.coeffs := by
  intro t
  simp [Full2.coeffs,integral,pol,coeff₀,line,grow]
  ring

theorem formulaShort2 : matchesForm true 2 Short2.coeffs := by
  intro t
  simp [Short2.coeffs,integral,pol,coeff₀,coeff₁,coeff₂,conic,offset,grow]
  ring

theorem degree2 {N : ℕ} (hl : 226779 ≤ N) (hu : N ≤ 1069105) : exponent N = 4 := by
  have a : IntervalResult false 2 226779 761138 :=
    interval formulaFull2 (by decide) (by decide) Full2.proved
  have b : IntervalResult true 2 987917 81189 :=
    interval formulaShort2 (by decide) (by decide) Short2.proved
  exact pair first_five.2.1 a b hl hu

theorem formulaFull3 : matchesForm false 3 Full3.coeffs := by
  intro t
  simp [Full3.coeffs,integral,pol,coeff₀,line,grow]
  ring

theorem formulaShort3 : matchesForm true 3 Short3.coeffs := by
  intro t
  simp [Short3.coeffs,integral,pol,coeff₀,coeff₁,coeff₂,conic,offset,grow]
  ring

theorem degree3 {N : ℕ} (hl : 1069106 ≤ N) (hu : N ≤ 4837053) : exponent N = 6 := by
  have a : IntervalResult false 3 1069106 3589473 :=
    interval formulaFull3 (by decide) (by decide) Full3.proved
  have b : IntervalResult true 3 4658579 178475 :=
    interval formulaShort3 (by decide) (by decide) Short3.proved
  exact pair first_five.2.2.1 a b hl hu

theorem formulaFull4 : matchesForm false 4 Full4.coeffs := by
  intro t
  simp [Full4.coeffs,integral,pol,coeff₀,line,grow]
  ring

theorem formulaShort4 : matchesForm true 4 Short4.coeffs := by
  intro t
  simp [Short4.coeffs,integral,pol,coeff₀,coeff₁,coeff₂,conic,offset,grow]
  ring

theorem degree4 {N : ℕ} (hl : 4837054 ≤ N) (hu : N ≤ 21412541) : exponent N = 8 := by
  have a : IntervalResult false 4 4837054 16241780 :=
    interval formulaFull4 (by decide) (by decide) Full4.proved
  have b : IntervalResult true 4 21078834 333708 :=
    interval formulaShort4 (by decide) (by decide) Short4.proved
  exact pair first_five.2.2.2.1 a b hl hu

theorem formulaFull5 : matchesForm false 5 Full5.coeffs := by
  intro t
  simp [Full5.coeffs,integral,pol,coeff₀,line,grow]
  ring

theorem formulaShort5 : matchesForm true 5 Short5.coeffs := by
  intro t
  simp [Short5.coeffs,integral,pol,coeff₀,coeff₁,coeff₂,conic,offset,grow]
  ring

theorem degree5 {N : ℕ} (hl : 21412542 ≤ N) (hu : N ≤ 93879802) : exponent N = 10 := by
  have a : IntervalResult false 5 21412542 71900497 :=
    interval formulaFull5 (by decide) (by decide) Full5.proved
  have b : IntervalResult true 5 93313039 566764 :=
    interval formulaShort5 (by decide) (by decide) Short5.proved
  exact pair first_five.2.2.2.2 a b hl hu

end Sumsets.Spectra.IntegerFamily.Certificates
