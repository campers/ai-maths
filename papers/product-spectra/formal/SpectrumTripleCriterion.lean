module

public import SpectrumPassZ
public import SpectrumPassUpper

/-! The exact dimension in Lemma 7, including the local statement. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Three
open Sumsets.Spectra.Many Family

variable {F : Family} {d c θ : ℝ} {n : ℕ}


namespace Drive

variable (H : Drive F d c θ n)
include H

theorem lower : Test H.book d := by
  refine ⟨H.normal,fun i hi _ => ?_⟩
  rcases H.split hi with rfl|rfl|rfl
  · exact H.visit_x
  · exact H.visit_y
  exact H.visit_z

theorem size : (F.E c).Nonempty ∧ dimH (F.E c) = ENNReal.ofReal d := by
  obtain ⟨he,hl⟩ := (finite_test _ _ H.dp.le).mpr H.lower
  rw [← H.eq_set]
  exact ⟨he, le_antisymm (H.upper he) hl⟩

theorem local_size {l w : ℝ} (h : l < w) :
    (F.E c ∩ Ioo l w).Nonempty ∧ dimH (F.E c ∩ Ioo l w) = ENNReal.ofReal d := by
  have he := H.size.2
  rw [← H.eq_set] at he ⊢
  obtain ⟨hne,hl⟩ := (local_test H.dp.le h).mp H.lower
  exact ⟨hne,le_antisymm ((dimH_mono inter_subset_left).trans_eq he) hl⟩

end Drive

theorem interpolation : Interpolation := fun _ _ _ _ _ H =>
  ⟨H.size.1,H.size.2,fun _ _ h => H.local_size h⟩

namespace Window

variable (H : Window F d c n)
include H

theorem dp : 0 < d := H.drive.dp
theorem cp : 0 < c := H.drive.cp

theorem size : (F.E c).Nonempty ∧ dimH (F.E c) = ENNReal.ofReal d := H.drive.size

theorem local_size {l w : ℝ} (h : l < w) :
    (F.E c ∩ Ioo l w).Nonempty ∧ dimH (F.E c ∩ Ioo l w) = ENNReal.ofReal d :=
  H.drive.local_size h

end Window

theorem criterion : Criterion := fun _ _ _ _ H => H.size

end Sumsets.Spectra.Three
