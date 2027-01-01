module

public import SpectrumColumnSize

/-! Size estimates for the three coefficients and both cleared forms. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Distribution

variable {m A : ℕ} {z t g j r : Plane}


theorem size_base (hm : 1 ≤ m) (hz : Bound z 1 1)
    (hg : Bound g (m-1) A) (hj : Bound j m A) :
    Bound (coeff₀ z g j) (2*m) (24*A^2) := by
  have u := ((Bound.nat 15).sub hz).mul (hg.pow 2)
  have v := (((Bound.nat 2).mul (hz.sub (Bound.nat 3))).mul hg).mul hj
  simp only [Nat.cast_ofNat] at u v
  exact (u.sub v).mono (by omega) (by apply le_of_eq; ring)

theorem size_middle (hm : 1 ≤ m) (hz : Bound z 1 1)
    (hg : Bound g (m-1) A) (hj : Bound j m A) (hr : Bound r 0 A) :
    Bound (coeff₁ z g j r) (2*m) (128*A^2) := by
  have u := (((Bound.nat 15).sub hz).mul hg).sub ((hz.sub (Bound.nat 3)).mul hj)
  have v := (((Bound.nat 4).mul (Bound.nat 11)).mul hj).mul (hj.sub hg)
  have h := (((Bound.nat 2).mul hr).mul u).add v
  simp only [Nat.cast_ofNat] at h
  exact h.mono (by omega) (by apply le_of_eq; ring)

theorem size_last (hm : 1 ≤ m) (hz : Bound z 1 1) (hj : Bound j m A) (hr : Bound r 0 A) :
    Bound (coeff₂ z j r) m (60*A^2) := by
  have u := ((Bound.nat 15).sub hz).mul hr
  have v := ((Bound.nat 4).mul (Bound.nat 11)).mul hj
  simp only [Nat.cast_ofNat] at u v
  exact (hr.mul (u.sub v)).mono (by omega) (by apply le_of_eq; ring)

theorem size_full (hm : 1 ≤ m) (hz : Bound z 1 1) (ht : Bound t 1 1)
    (hg : Bound g (m-1) A) (hj : Bound j m A) :
    Bound (line z t g j) (2*m+2) (2^18*A^2) := by
  have u := (size_base hm hz hg hj).mul ht
  have v := ((Bound.nat 144).mul hj).mul (hj.sub hg)
  simp only [Nat.cast_ofNat] at v
  apply (u.add v).mono (by omega)
  ring_nf
  exact Nat.mul_le_mul_left _ (by decide)

theorem size_side (hm : 1 ≤ m) (hz : Bound z 1 1) (ht : Bound t 1 1)
    (hg : Bound g (m-1) A) (hj : Bound j m A) (hr : Bound r 0 A) :
    Bound (conic z t g j r) (2*m+2) (2^18*A^2) := by
  have u := (((Bound.nat 11).pow 2).mul (size_base hm hz hg hj)).mul (ht.pow 2)
  have v := (((Bound.nat 36).mul (Bound.nat 11)).mul (size_middle hm hz hg hj hr)).mul ht
  have w := ((Bound.nat 36).pow 2).mul (size_last hm hz hj hr)
  simp only [Nat.cast_ofNat] at u v w
  apply ((u.add v).add w).mono (by omega)
  ring_nf
  exact Nat.mul_le_mul_left _ (by decide)

end Sumsets.Spectra.IntegerFamily.Distribution
