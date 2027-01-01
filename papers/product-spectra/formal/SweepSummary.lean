module

public import SweepQuestion
public import SweepRows
public import SweepControls
public import ExamplesFirst

/-! Exact field degrees at all 93,812,981 integer parameters in §12. -/

public section
namespace Sumsets.Spectra.IntegerFamily.Certificates
open Intervals

theorem exact_degrees : FieldDegrees := by
  intro N hN hu
  rcases le_or_gt N 226778 with h|h
  · rw [ite_eq_left h]
    exact first_degrees N hN h
  rw [ite_eq_right (by omega : N ≠ 152772),ite_eq_right h.not_ge]
  split
  · exact degree2 (by omega) (by omega)
  split
  · exact degree3 (by omega) (by omega)
  split
  · exact degree4 (by omega) (by omega)
  exact degree5 (by omega) hu

theorem unique_rational : OnlyRational := by
  intro N hN hu
  have hd := exact_degrees N hN hu
  have he : exponent N = 1 ↔ ∃ q : ℚ, (q:ℝ) = dim N := minpoly.natDegree_eq_one_iff
  rw [← he,hd]
  split_ifs <;> omega

theorem degree_table : FieldDegrees ∧ OnlyRational :=
  ⟨exact_degrees,unique_rational⟩

end Sumsets.Spectra.IntegerFamily.Certificates
