module

public import SpectrumBounded
public import SpectrumAlgebraic

/-! The same test covers arbitrary real prescriptions, including empty lists, infeasible data and zero rows. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Finite
open Sumsets.Spectra.Many

variable {W : ℝ} {I : Set ℝ}


open Sumsets.MulGrid

theorem zero_local (hw : 1 < W) (hi : I ⊆ Ico 1 W) {l u : ℝ} (h : l < u) :
    size (levels W I (fun _ => 0) ∩ Ioo l u) (2/(1+W)) := by
  have hi' : ∀ i ∈ I, 1 ≤ i := fun _ h => (hi h).1
  have hs := zero_size hw hi'
  have ht := zero_survives hw hi' h (fun _ => ∅) (by simp)
  rw [iUnion_empty,sdiff_empty] at ht
  exact ⟨hs.1,le_antisymm ((dimH_mono inter_subset_left).trans_eq hs.2.1)
    (large_dim hs.1.le ht),ht⟩

theorem criterion : Criterion := by
  intro W I a hw hf hi d hd
  have go : (levels W I a).Nonempty → ENNReal.ofReal d ≤ dimH (levels W I a) →
      accepts W I a d := by
    intro he hx
    rcases Alg.alternatives hf (fun _ h => hi h) he with h|⟨x,h,hc,hp⟩
    · have hs := zero_size (S:=I) hw (fun _ hh => (hi hh).1)
      rw [Alg.zero_set h,hs.2.1,ENNReal.ofReal_le_ofReal_iff hs.1.le] at hx
      exact .inl ⟨h,hx⟩
    let D : Data := ⟨W,I,a,x,hf,h,hc,hp⟩
    exact .inr ⟨x,hf,h,hc,hp,bounded_iff.mpr ((finite_test D d hd).mp ⟨he,hx⟩)⟩
  have back : accepts W I a d → ∀ l u : ℝ, l < u →
      (levels W I a ∩ Ioo l u).Nonempty ∧
      ENNReal.ofReal d ≤ dimH (levels W I a ∩ Ioo l u) := by
    rintro (⟨h,hh⟩|⟨x,hf',h,hc,hp,hs⟩) l u hl
    · rw [Alg.zero_set h]
      have hz := zero_local hw hi hl
      exact ⟨hz.nonempty, (ENNReal.ofReal_le_ofReal hh).trans_eq hz.2.1.symm⟩
    exact (local_test (D:=⟨W,I,a,x,hf',h,hc,hp⟩) hd hl).mp (bounded_iff.mp hs)
  constructor
  · refine ⟨fun h => go h.1 h.2,?_⟩
    intro h
    obtain ⟨he,hb⟩ := back h 0 1 zero_lt_one
    exact ⟨he.mono inter_subset_left,hb.trans (dimH_mono inter_subset_left)⟩
  intro l u h
  exact ⟨fun he => go (he.1.mono inter_subset_left) (he.2.trans (dimH_mono inter_subset_left)),
    fun hs => back hs l u h⟩

theorem nonempty_iff (hw : 1 < W) (hf : I.Finite) (hi : I ⊆ Ico 1 W) (a : ℝ → ℝ) :
    (levels W I a).Nonempty ↔ accepts W I a 0 := by
  simpa using (criterion W I a hw hf hi 0 le_rfl).1

end Sumsets.Spectra.Finite
