module

public import SpectrumClosedChoice

/-! A finite union of closed graphs on every bounded interval gives continuity on the whole ray. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees


theorem graph_eq (B : ℝ) :
    Function.graph (point B) = ⋃ n ∈ Icc 1 ⌈B⌉₊, sheet B n := by
  ext ⟨x,y⟩
  rw [mem_iUnion₂]
  change point B x = y ↔ ∃ n, ∃ _h : n ∈ Icc 1 ⌈B⌉₊, ∃ θ : unit, cert n x y θ
  constructor
  · rintro rfl
    obtain ⟨n,θ,H⟩ := selected x.2.1
    have hn := ((count_bound x.2.1 H).trans x.2.2).trans (Nat.le_ceil B)
    exact ⟨n,⟨H.index,by exact_mod_cast hn⟩,⟨θ,Ioc_subset_Icc_self H.fraction⟩,certify x.2.1 H⟩
  rintro ⟨n,hn,θ,hc⟩
  exact Subtype.ext (of_selected x.2.1 (cert_select x.2.1 y.2 θ.2 hn.1 hc))

theorem on_box (B : ℝ) : ContinuousOn dim (Base B) := by
  have : CompactSpace domain := compactSpace_Icc _ _
  have hc : Continuous (point B) := by
    apply continuous_of_isClosed_graph
    rw [graph_eq]
    exact (finite_Icc _ _).isClosed_biUnion fun n _ => sheet_closed B n
  exact continuousOn_iff_continuous_domRestrict.mpr (continuous_subtypeVal.comp hc)

theorem continuous : ContinuousOn dim (Ici 66822) := by
  intro N h
  have ht : N < N+1 := by linarith
  apply ((on_box (N+1)) N ⟨h,ht.le⟩).mono_of_mem_nhdsWithin
  rw [Base,← Ici_inter_Iic]
  exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds ht))

theorem increasing : Increasing := ⟨strict,continuous⟩

end Sumsets.Spectra.IntegerFamily
