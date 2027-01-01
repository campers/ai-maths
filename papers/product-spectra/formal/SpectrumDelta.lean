module

public import SpectrumCrossOrder

/-! Unique roots of the crossing equation vary continuously. Their graphs are closed and the rate interval is compact. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {d θ c : ℝ} {n : ℕ}


@[expose] def delta (n : ℕ) (θ c : ℝ) : ℝ := sInf {d | Cross c d θ n}

@[expose] def elapsed (n : ℕ) (θ c : ℝ) := second.Q (delta n θ c) θ n

theorem Cross.delta_eq (H : Cross c d θ n) : delta n θ c = d := by
  have he : {e | Cross c e θ n} = {d} := by
    ext e
    exact ⟨fun h => (show Cross c e θ n from h).unique H,
      fun h => (mem_singleton_iff.mp h).symm ▸ H⟩
  rw [delta,he,csInf_singleton]

theorem cross (hc : c ∈ rangeC) (he : θ ∈ unit)
    (hn : 1 ≤ n) (ht : 2 ≤ n ∨ θ = 1) : Cross c (delta n θ c) θ n := by
  obtain ⟨d,h⟩ := exists_cross hc he hn ht
  rw [h.delta_eq]
  exact h

theorem standard (hc : c ∈ rangeC) (hn : 1 ≤ n) :
    Cross c (delta n 1 c) 1 n := cross hc full_param hn (Or.inr rfl)

section Continuity

variable {X : Type} [TopologicalSpace X] {s : Set X} {a w : X → ℝ}
  (ha : ContinuousOn a s) (hw : ContinuousOn w s)
  (hc : MapsTo a s rangeC) (he : MapsTo w s unit)
  (hn : 1 ≤ n) (ht : ∀ x ∈ s, 2 ≤ n ∨ w x = 1)
include ha hw hc he hn ht

theorem cont_delta : ContinuousOn (fun x => delta n (w x) (a x)) s := by
  have hall (x : s) := cross (hc x.2) (he x.2) hn (ht x x.2)
  let f : s → domain := fun x => ⟨_,(hall x).rate⟩
  let g (p : s × domain) := residual (a p.1) p.2 (w p.1) n
  have h : Continuous g := by
    rw [← continuousOn_univ]
    exact cont_residual (continuous_subtypeVal.comp continuous_snd).continuousOn
      (hw.domRestrict.comp continuous_fst).continuousOn (fun p _ => p.2.2) (fun p _ => he p.1.2)
      (ha.domRestrict.comp continuous_fst).continuousOn n
  have hg : Function.graph f = {p | g p = 0} := by
    ext ⟨x,y⟩
    change f x = y ↔ residual (a x) y (w x) n = 0
    constructor
    · rintro rfl
      exact (hall x).root
    intro hh
    exact Subtype.ext ((hall x).unique ⟨hc x.2,y.2,he x.2,hn,hh⟩)
  have : CompactSpace domain := compactSpace_Icc _ _
  have hf : Continuous f := continuous_of_isClosed_graph (hg.symm ▸ isClosed_eq h continuous_const)
  exact continuousOn_iff_continuous_domRestrict.mpr (continuous_subtypeVal.comp hf)

theorem cont_elapsed : ContinuousOn (fun x => elapsed n (w x) (a x)) s :=
  cont_time (cont_delta ha hw hc he hn ht) hw
    (fun _ h => (cross (hc h) (he h) hn (ht _ h)).rate) he n

end Continuity

end Sumsets.Spectra.IntegerFamily
