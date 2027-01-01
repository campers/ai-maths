module

public import SpectrumListQuestion

/-! Elementary row and ratio bounds. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Many

variable {D : Data} {i j d t v w : ℝ}

namespace Data
theorem mem (D : Data) : D.x ∈ D.I := D.first.1
theorem left (h : i ∈ D.I) : D.x ≤ i := D.first.2.2.2.2 i h
theorem start (D : Data) : 1 ≤ D.x := D.first.2.1
theorem one (h : i ∈ D.I) : 1 ≤ i := D.start.trans (left h)
theorem pos (h : i ∈ D.I) : 0 < i := zero_lt_one.trans_le (one h)
theorem below (h : i ∈ D.I) : i < D.W := (D.cap i h).1
theorem wide (D : Data) : 1 < D.W := D.start.trans_lt (below D.mem)
theorem wp (D : Data) : 0 < D.W := zero_lt_one.trans D.wide
theorem ap (D : Data) : 0 < D.a D.x := D.first.2.2.2.1
theorem ann (h : i ∈ D.I) : 0 ≤ D.a i := (D.cap i h).2.1
theorem bound (h : i ∈ D.I) : D.a i ≤ D.M i := (D.cap i h).2.2
theorem mp (h : i ∈ D.I) : 0 < D.M i := div_pos (sub_pos.mpr (below h)) D.wp
theorem mlt (h : i ∈ D.I) : D.M i < 1 := (div_lt_one D.wp).mpr (sub_lt_self _ (pos h))
theorem small (h : i ∈ D.I) : D.a i < 1 := (bound h).trans_lt (mlt h)
theorem id_m (D : Data) (i : ℝ) : D.W*D.M i = D.W-i :=
  mul_div_cancel₀ _ D.wp.ne'
theorem gt (D : Data) : 1 < D.growth := by
  rw [growth,lt_div_iff₀ (sub_pos.mpr (small D.mem))]
  linarith only [D.ap,D.start]
theorem grows (h : D.x + D.a D.x * v ≤ t) (ht : t ≤ v) : D.growth ≤ t := by
  rw [growth,div_le_iff₀ (sub_pos.mpr (small D.mem))]
  linarith only [h,mul_le_mul_of_nonneg_left ht D.ap.le]
theorem limit (D : Data) : D.growth ≤ D.W := by
  have h := (le_div_iff₀ D.wp).mp ((D.cap D.x D.mem).2.2)
  exact grows (by linarith only [h]) le_rfl

end Data
end Sumsets.Spectra.Many
