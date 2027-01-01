module

public import RationalLift
public import SpectrumUniversalTest

/-! Exact comparison with the geometric dimension, globally and on any open interval. -/

@[expose] public section
namespace Sumsets.Spectra.Decide

open Set

theorem decision : Decision := by
  intro W I a d hw hi hd
  have hw' : 1 < (W:ℝ) := by exact_mod_cast hw
  have hi' : points I ⊆ Ico 1 (W:ℝ) := by
    intro z hz
    obtain ⟨i,hh,rfl⟩ := points_mem.mp hz
    exact ⟨by exact_mod_cast (hi i hh).1,by exact_mod_cast (hi i hh).2⟩
  have hc := Finite.criterion W (points I) (values a) hw' (points_finite I) hi' d
    (by exact_mod_cast hd)
  rw [slice_eq]
  exact ⟨(answer_iff hd).trans hc.1.symm,
    fun l u h => (answer_iff hd).trans (hc.2 l u h).symm⟩

theorem nonempty {W : ℚ} {I : List ℚ} {a : ℚ → ℚ}
    (hw : 1 < W) (hi : ∀ i ∈ I, 1 ≤ i ∧ i < W) :
    answer W I a 0 ↔ (slice W I a).Nonempty := by
  simpa using (decision W I a 0 hw hi le_rfl).1

end Sumsets.Spectra.Decide
