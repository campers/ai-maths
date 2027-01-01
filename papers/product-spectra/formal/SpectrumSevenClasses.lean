module

public import SpectrumBinaryClasses
public import SpectrumSmallExceptions
public import SpectrumDropTest

/-! Both eliminants are irreducible away from a uniformly bounded list at each dyadic index. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.AllRoots
open Polynomial

theorem no_complement {p f : ℚ[X]} (hp : p ≠ 0) (hf : Irreducible f)
    (hd : f ∣ p) (hs : p.natDegree ≤ f.natDegree+2)
    (hr : ∀ z : ℂ, aeval z p = 0 → 2 < (minpoly ℚ z).natDegree) :
    Irreducible p := by
  obtain ⟨q,rfl⟩ := hd
  have hq := right_ne_zero_of_mul hp
  rw [natDegree_mul hf.ne_zero hq] at hs
  apply irreducible_mul_iff.mpr
  left
  refine ⟨hf,isUnit_iff_degree_eq_zero.mpr ?_⟩
  by_contra h
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ q h
  have hm := hr z (by rw [map_mul,hz,mul_zero])
  exact hm.not_ge ((natDegree_le_of_dvd (minpoly.dvd ℚ z hz) hq).trans (by omega))

theorem seven_classes : SevenClasses := by
  obtain ⟨B,hB⟩ := small_exceptions
  refine ⟨B,?_⟩
  intro k hk m
  obtain ⟨E,hE,h⟩ := hB m
  refine ⟨E,hE,?_⟩
  intro N hN hv hn c a b r hb
  obtain ⟨f,hf,hd,hs⟩ := Binary.large_factors k N hk hN.1 hv a b r hb
  change 2*m-2 ≤ f.natDegree at hs
  obtain ⟨i,a',b',r',c',s,H⟩ := build_root hN.1
  have hc := H.cap
  rw [H.input] at hc
  have hm := hN.2.1
  have he := degree_eq hm hc hb
  change (equation a b r c m).natDegree = 2*m at he
  have hp : equation a b r c m ≠ 0 := by
    intro eq
    rw [eq,natDegree_zero] at he
    omega
  have hi := no_complement hp hf hd (by rw [he];omega) (h N hN hn a b r hb)
  exact ⟨hi,fun hz => Distribution.degree_good hN.1 hm hb rfl hz hi⟩

end Sumsets.Spectra.IntegerFamily.AllRoots
