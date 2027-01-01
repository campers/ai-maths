module

public import ProductUpper
public import ProductSchedules

/-! Hausdorff dimension and critical size in every open interval. -/

public section
noncomputable section
open Set Filter
open scoped Topology
namespace Sumsets.MulGrid
open Sumsets.Sieve Sumsets.Node

open MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal MeasureTheory Pointwise
open Sumsets.Back

variable {r s d z a b : ℝ} {A B : Set ℝ}

theorem size_by_mass (hd : 0 ≤ d) (hu : dimH A ≤ ENNReal.ofReal d)
    (hl : ∀ a b, a < b → Survives d (A ∩ Ioo a b)) : LocalSize d A := by
  intro a b hab
  refine ⟨le_antisymm ((dimH_mono inter_subset_left).trans hu) ?_,thick (hl a b hab),fun _ => hl a b hab⟩
  have hh : LargeAt d (A ∩ Ioo a b) := by
    simpa only [iUnion_empty,sdiff_empty] using
      hl a b hab (fun _ => ∅) (by simp)
  obtain ⟨_,hmeas⟩ := hh (fun _ => A ∩ Ioo a b) (fun _ hx => mem_iUnion.mpr ⟨0,hx⟩)
  have h := le_dimH_of_hausdorffMeasure_eq_top (s := A ∩ Ioo a b) (d := ⟨d,hd⟩) hmeas
  exact (ENNReal.ofReal_coe_nnreal (p := ⟨d,hd⟩)).le.trans h

theorem size_by_volume (h : volume (Aᶜ) = 0) : LocalSize 1 A := by
  intro a b hab
  have hm : volume (A ∩ Ioo a b) ≠ 0 := by
    intro hh
    have hz : volume (Ioo a b) = 0 := by
      refine measure_mono_null ?_ (measure_union_null h hh)
      intro x hx
      exact or_iff_not_imp_left.mpr fun hc => ⟨not_not.mp hc,hx⟩
    rw [Real.volume_Ioo] at hz
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hz
  have hc : ThickCover (A ∩ Ioo a b) := by
    intro U hu
    by_contra! hh
    exact hm (measure_mono_null hu (measure_iUnion_null fun n =>
      measure_mono_null subset_closure (le_antisymm (hh n) bot_le)))
  refine ⟨?_,hc,fun hh => (lt_irrefl _ hh).elim⟩
  rw [ENNReal.ofReal_one]
  refine le_antisymm ((dimH_mono (subset_univ _)).trans Real.dimH_univ.le) ?_
  have hu := le_dimH_of_hausdorffMeasure_ne_zero (s := A ∩ Ioo a b) (d := 1)
    (by simpa only [NNReal.coe_one,hausdorffMeasure_real] using hm)
  simpa only [ENNReal.coe_one] using hu

theorem factor_spectrum : FactorSpectrum := by
  refine ⟨?_,?_,fun _ hz => two_factors_full hz⟩
  case refine_2 =>
    intro A ha z hp
    have hz := class_prod_ne ha liouville_class hp
    obtain ⟨hu,hv⟩ := zero_dims (A := A) hz
    have hh := fun {a b : ℝ} (hab : a < b) =>
      factor_mass ha liouville_class (unbounded_schedule ha) hp le_rfl zero_lt_one hab
    rw [← ENNReal.ofReal_zero] at hu hv
    exact ⟨size_by_mass le_rfl hu.le (fun _ _ hab => (hh hab).1),
      size_by_mass le_rfl hv.le (fun _ _ hab => (hh hab).2)⟩
  intro r s hr hs z hp
  have hz := class_prod_ne (finite_class hr) (finite_class (hr.trans hs)) hp
  rcases (hr.trans hs).eq_or_lt with ht|ht
  · have hr' : r = 2 := by linarith
    subst r
    subst s
    rw [div_self (two_ne_zero (α := ℝ))]
    exact ⟨size_by_volume (two_factors_full hz),size_by_volume (two_factors_full hz)⟩
  have hs₀ : 0 < s := by linarith
  have hd : 0 < 2/s := by positivity
  have hd' := (div_lt_one hs₀).mpr ht
  have he : s*(2/s) ≤ 2 := (mul_div_cancel₀ _ hs₀.ne').le
  have hh := fun {a b : ℝ} (hab : a < b) =>
    factor_mass (finite_class hr) (finite_class ht.le) (ordinary_schedule hr hs he) hp hd.le hd' hab
  refine ⟨size_by_mass hd.le ((dim_factors (finite_class ht.le) hz).trans (exact_upper ht))
    (fun _ _ hab => (hh hab).1),size_by_mass hd.le ?_
    (fun _ _ hab => (hh hab).2)⟩
  apply le_trans _ (exact_upper ht)
  exact dimH_mono (fun _ h => h.1)

end Sumsets.MulGrid
