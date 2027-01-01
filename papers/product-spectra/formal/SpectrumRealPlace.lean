module

public import SpectrumSmallField
public import Mathlib.NumberTheory.Height.NumberField

/-! The contribution of a single real place to the height of the reciprocal. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees


open Height NumberField

theorem log_at_place {K : Type*} [Field K] [NumberField K] (v : InfinitePlace K) (x : K) :
    Real.log (v x) ≤ logHeight₁ x := by
  rw [NumberField.logHeight₁_eq]
  refine le_trans ?_ (le_add_of_nonneg_right (finsum_nonneg fun _ => Real.posLog_nonneg))
  calc
    Real.log (v x) ≤ Real.posLog (v x) := le_max_right _ _
    _ ≤ v.mult * Real.posLog (v x) :=
      le_mul_of_one_le_left Real.posLog_nonneg InfinitePlace.one_le_mult
    _ ≤ _ := Finset.single_le_sum
      (f:=fun w : InfinitePlace K => w.mult*Real.posLog (w x))
      (fun _ _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg) (Finset.mem_univ v)

/-- This uses the logarithmic height without division by the degree. -/
theorem real_place (L : IntermediateField ℚ ℝ) [NumberField L] (x : L) :
    -Real.log (x:ℝ) ≤ logHeight₁ x := by
  have h := log_at_place (InfinitePlace.mk
    (Complex.ofRealHom.comp L.val.toRingHom)) (x⁻¹)
  simpa [InfinitePlace.apply,Real.log_abs,Real.log_inv,logHeight₁_inv] using h

end Sumsets.Spectra.IntegerFamily
