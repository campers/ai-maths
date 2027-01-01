module

public import SpectrumImage
public import SpectrumTransfer

/-! Every positive degree for the Hausdorff dimension in family I. Each degree occurs densely in some interval of the third value. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.AllDegrees
open Polynomial Sumsets.Spectra.Three Sumsets.Spectra.Three.Family

variable {d : ℝ} {n : ℕ}


theorem example_of_window {c : ℚ} {k : ℕ} (h : Three.Window first d c n)
    (he : (minpoly ℚ d).natDegree = k) : Realises k c := by
  have hp : 0 < (c:ℝ) := h.cp
  refine ⟨by exact_mod_cast hp,h.size.1,?_,?_⟩
  · rw [h.size.2,ENNReal.toReal_ofReal h.dp.le,he]
  intro r s hrs
  rw [h.size.2]
  exact h.local_size hrs

theorem choose_one {a b : ℝ} (he : height n d ∈ Ioo a b)
    (hw : ∀ᶠ x in 𝓝 d, Three.Window first x (height n x) n) :
    ∃ c : ℚ, (c:ℝ) ∈ Ioo a b ∧ Realises 1 c := by
  have h := hw.self_of_nhds
  have hc := (cont_height n).continuousAt (Icc_mem_nhds h.lo h.hi)
  obtain ⟨l,u,hl,hu⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem (hc.preimage_mem_nhds (Ioo_mem_nhds he.1 he.2)) hw)
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (hl.1.trans hl.2)
  obtain ⟨hs,ht⟩ := hu (show (q:ℝ) ∈ Ioo l u from ⟨hq,hq'⟩)
  obtain ⟨c,hc'⟩ := rat_height n q (inside ht)
  refine ⟨c,hc' ▸ (show height n q ∈ Ioo a b from hs),?_⟩
  exact example_of_window (d := q) (n := n) (hc' ▸ ht)
    (minpoly.natDegree_eq_one_iff.mpr ⟨q,by simp⟩)

theorem dense_degrees : DenseDegrees := by
  intro k hk
  by_cases h : k = 1
  · subst k
    obtain ⟨l,u,hl,hu,hh⟩ := image_interval (n := 1) le_rfl
    refine ⟨l,u,hl,hu,?_⟩
    intro a b ha hab hb
    obtain ⟨v,hv,hv'⟩ := exists_between hab
    obtain ⟨d,he,hw⟩ := hh v ⟨ha.trans_lt hv,hv'.trans_le hb⟩
    exact choose_one (by rw [he]; exact ⟨hv,hv'⟩) hw
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨l,u,hl,hu,hh⟩ := image_interval (n := n) (by omega)
  refine ⟨l,u,hl,hu,?_⟩
  intro a b ha hab hb
  obtain ⟨c,hc,hs⟩ := choose_irreducible n hab
  obtain ⟨d,he,hw⟩ := hh c ⟨ha.trans_lt hc.1,hc.2.trans_le hb⟩
  have hd := hw.self_of_nhds
  exact ⟨c,hc,example_of_window (d := d) (n := n) (he ▸ hd) (hs d (inside hd) he)⟩

theorem every_degree : EveryDegree := by
  intro k hk
  obtain ⟨l,u,_,hu,hh⟩ := dense_degrees k hk
  obtain ⟨c,_,hc⟩ := hh l u le_rfl hu le_rfl
  exact ⟨c,hc⟩

end Sumsets.Spectra.AllDegrees
