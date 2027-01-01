module

public import SpectrumSufficient
public import SpectrumNecessary

/-! Proposition 5, with the same test valid in every nonempty open interval. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Many

variable {D : Data} {i j d t v w : ℝ}

theorem finite_test : FiniteTest :=
  fun _ _ hd => ⟨fun h => necessary h hd,Flow.sufficient hd⟩

theorem local_test (hd : 0 ≤ d) {v w : ℝ} (hv : v < w) :
    Test D d ↔ (D.E ∩ Ioo v w).Nonempty ∧ ENNReal.ofReal d ≤ dimH (D.E ∩ Ioo v w) :=
  ⟨fun h => Flow.sufficient_local hd h hv,fun h => (finite_test _ _ hd).mp
    ⟨h.1.mono inter_subset_left,h.2.trans (dimH_mono inter_subset_left)⟩⟩

theorem existence : D.E.Nonempty ↔ Test D 0 := by
  rw [← finite_test D 0 le_rfl]
  simp [Data.AtLeast]

end Sumsets.Spectra.Many
