module

public import ProductPackingUpper
public import ProductSize

/-! Packing dimension from the countable-cover property of both factor sets. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped Pointwise ENNReal Topology MeasureTheory
namespace Sumsets

namespace Packing

/-- The conclusion of Theorem 5 from packing measure, without a box-dimension identity. -/
theorem dimP_eq_one {A : Set ℝ} {a b : ℝ} (hA : A ⊆ Ioo a b) (hab : a < b)
    (ha : ThickCover A) : dimP A = 1 := by
  apply le_antisymm
  · have tend : Tendsto ENNReal.ofReal (𝓝[>] (1:ℝ)) (𝓝 1) := by
      simpa using tendsto_nhdsWithin_of_tendsto_nhds
        (s := Ioi (1:ℝ)) (ENNReal.continuous_ofReal.tendsto 1)
    apply ge_of_tendsto tend
    filter_upwards [eventually_mem_nhdsWithin] with d hd
    change 1 < d at hd
    exact iInf_le_of_le d (iInf_le_of_le (zero_le_one.trans hd.le)
      (iInf_le_of_le (mass_zero hA hab hd) le_rfl))
  refine le_iInf fun d => le_iInf fun _ => le_iInf fun h => ?_
  have hd : 1 ≤ d := by
    by_contra! hlt
    exact ENNReal.zero_ne_top (h.symm.trans (mass_top ha hlt))
  simpa using ENNReal.ofReal_le_ofReal hd

end Packing

namespace MulGrid

theorem packing_spectrum : PackingSpectrum := by
  intro A B hA hB z hz a b hab
  apply Packing.dimP_eq_one inter_subset_right hab
  rcases hB with ⟨s,hs,rfl⟩|rfl
  · rcases hA with ⟨r,hr,rfl⟩|rfl
    · rcases le_total r s with h|h
      · exact ((factor_spectrum.1 r s hr h z hz).1 a b hab).2.1
      · rw [mul_comm] at hz
        exact ((factor_spectrum.1 s r hs h z hz).2 a b hab).2.1
    · rw [mul_comm] at hz
      exact ((factor_spectrum.2.1 _ (finite_class hs) z hz).2 a b hab).2.1
  exact ((factor_spectrum.2.1 _ hA z hz).1 a b hab).2.1

end MulGrid

end Sumsets
