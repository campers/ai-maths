module

public import SpectrumSevenClasses
public import SpectrumSevenBlocks
public import SpectrumFullBand

/-! A uniform lower count for exact degrees in every subinterval of the dyadic windows. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.AllRoots
open Sumsets.Spectra.Three.Family

theorem seven_count : SevenCount := by
  obtain ⟨B,hB⟩ := seven_classes
  refine ⟨B,?_⟩
  intro k l s hk h
  obtain ⟨E,hE,hf⟩ := hB k hk
  obtain ⟨D,hD,hd,hs⟩ := count_seven l s E
  refine ⟨D,hD,?_,hs.trans (Nat.add_le_add_left hE _)⟩
  intro N hn
  obtain ⟨hv,he⟩ := hd N hn
  refine ⟨hv,?_⟩
  obtain ⟨c,u,H⟩ := window_root (h N (hD hn)) (show 1 ≤ (2:ℕ)^k by exact Nat.one_le_pow _ _ (by decide))
  have hr : rangeOf N (2^k) := ⟨H.large_N,H.index,by rw [← ell_value];exact H.elapsed.2⟩
  have hp := H.poly
  rw [H.input] at hp
  exact (hf N hr hv he 587 1276 0 (Or.inl ⟨rfl,rfl,rfl⟩)).2 hp

end Sumsets.Spectra.IntegerFamily.AllRoots
