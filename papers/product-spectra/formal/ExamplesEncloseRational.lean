module

public import ExamplesRationalTrace
public import ExamplesEnclosure

/-! A rational certificate giving strict lower and upper bounds for the dimension. -/

public section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Intervals
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

theorem check_rate_ok {n : ℕ} {N l u θ φ : ℚ} (h : checkRate n N l u θ φ) :
    (l:ℝ) < dim N ∧ dim N < (u:ℝ) := by
  rw [checkRate,decide_eq_true_eq] at h
  obtain ⟨hN,hn,ht,hp,ho,hf,hd,he,hx,hy,hl,hu⟩ := h
  refine enclosed (by exact_mod_cast hN) hn (θ:=(θ:ℝ)) (φ:=(φ:ℝ))
    (by exact_mod_cast ht) (by exact_mod_cast hp) (by exact_mod_cast ho)
    (by exact_mod_cast hf) (in_domain hd) (in_domain he) ?_ ?_ ?_ ?_
  · simpa only [sign_cast _ _ _ _ hn,Rat.cast_zero] using (Rat.cast_lt (K:=ℝ)).mpr hx
  · simpa only [sign_cast _ _ _ _ hn,Rat.cast_zero] using (Rat.cast_lt (K:=ℝ)).mpr hy
  · have h' := (Rat.cast_le (K:=ℝ)).mpr hl
    push_cast at h'
    rwa [qOf,← (trace_cast l θ n).2]
  have h' := (Rat.cast_le (K:=ℝ)).mpr hu
  rw [qOf,← (trace_cast u φ n).2,factor,ell_value]
  push_cast [apply_ite] at h'
  have hφ : (φ:ℝ) = 1 ↔ φ = 1 := by
    constructor <;> intro hv <;> exact_mod_cast hv
  simpa only [hφ] using h'

theorem enclose_ok {n : ℕ} {N l u : ℚ} (h : enclose n N l u) :
    (l:ℝ) < dim N ∧ dim N < (u:ℝ) :=
  check_rate_ok h

end Sumsets.Spectra.IntegerFamily.Intervals
