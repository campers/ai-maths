module

public import ProductProblem
public import ProductFibreQuestion
public import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-! The upper dimension and the full-measure endpoint. -/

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

theorem scale_lipschitz (z : ℝ) :
    LipschitzWith ⟨|z|,abs_nonneg _⟩ (fun x : ℝ => z*x) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq,Real.dist_eq,← mul_sub,abs_mul]
  exact le_rfl

theorem dim_factors (hb : ExponentClass B) (hz : z ≠ 0) :
    dimH (Factors z A B) ≤ dimH B := by
  refine le_trans (dimH_mono ?_) ((scale_lipschitz z).dimH_image_le B)
  rintro x ⟨_,h⟩
  refine ⟨_,class_inv hb h,?_⟩
  rw [inv_div]
  exact mul_div_cancel₀ _ hz

theorem exact_upper (hs : 2 < s) : dimH (Exact s) ≤ ENNReal.ofReal (2/s) := by
  have hs₀ : 0 < s := by linarith
  apply limit_dim (by positivity)
  intro U hu
  have hu₀ := lt_trans (by positivity : 0 < 2/s) hu
  obtain ⟨v,hv,ht⟩ := exists_between (max_lt hs
    ((div_lt_iff₀ hu₀).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hs₀).mp hu)))
  obtain ⟨hv,hv'⟩ := max_lt_iff.mp hv
  have hp : 0 < v := by linarith
  apply le_trans _ ((high_dim hv).trans (ENNReal.ofReal_le_ofReal ?_))
  · apply dimH_mono
    intro x hx
    obtain ⟨w,hw,hh,_⟩ := IsLUB.exists_between hx ht
    exact infinite_of_order hp (order_of_infinite (hp.trans hh) hw hh)
  · rw [div_le_iff₀ hp,mul_comm]
    exact ((div_lt_iff₀ hu₀).mp hv').le

theorem infinite_upper : dimH {x | Liouville x} = 0 := by
  rw [agreement.2.1]
  exact le_antisymm ((dimH_mono (fun _ h => Or.inr h)).trans exceptional_zero.le) bot_le

theorem zero_dims (hz : z ≠ 0) :
    dimH (Factors z A {x | Liouville x}) = 0 ∧ dimH (Factors z {x | Liouville x} A) = 0 := by
  refine ⟨le_antisymm ((dim_factors liouville_class hz).trans infinite_upper.le) bot_le,
    le_antisymm ((dimH_mono ?_).trans infinite_upper.le) bot_le⟩
  exact fun _ h => h.1

theorem two_full : volume ((Exact 2)ᶜ) = 0 := by
  let I := {q : ℚ // 2 < (q : ℝ)}
  let F (q : I) := {z | (q.val:ℝ) ∈ RationalOrders z}
  have hF (q : I) : volume (F q) = 0 := by
    rw [← hausdorffMeasure_real]
    have hh : dimH (F q) < (1 : ℝ≥0) := by
      refine (high_dim q.property).trans_lt ?_
      rw [ENNReal.coe_one]
      exact ENNReal.ofReal_lt_one.mpr ((div_lt_one (by linarith [q.property] : 0 < (q.val:ℝ))).mpr
        q.property)
    exact hausdorffMeasure_of_dimH_lt (d := 1) (s := F q) hh
  have hz : volume {z : ℝ | ¬Irrational z ∨ ¬ BddAbove (RationalOrders z)} = 0 := by
    rw [← hausdorffMeasure_real]
    exact hausdorffMeasure_of_dimH_lt (d := 1)
      (s := {z : ℝ | ¬Irrational z ∨ ¬ BddAbove (RationalOrders z)})
      (by rw [exceptional_zero];simp)
  apply measure_mono_null _ (measure_union_null hz (measure_iUnion_null hF))
  intro x hx
  by_cases hi : Irrational x
  · right
    by_contra ho
    apply hx
    have h : (2:ℝ) ∈ RationalOrders x := by
      refine (Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational hi).mono ?_
      intro p hp
      rw [mem_ofPred_eq,Real.rpow_two]
      exact le_of_lt hp
    refine ⟨?_,fun _ h' => h' h⟩
    intro t ht
    by_contra! hgt
    obtain ⟨q,hq,hh⟩ := exists_rat_btwn hgt
    have hp : 0 < (q:ℝ) := by linarith
    exact ho (mem_iUnion.mpr ⟨⟨q,hq⟩,infinite_of_order hp
      (order_of_infinite (hp.trans hh) ht hh)⟩)
  exact Or.inl (Or.inl hi)

theorem two_factors_full (hz : z ≠ 0) :
    volume ((Factors z (Exact 2) (Exact 2))ᶜ) = 0 := by
  have hh : volume ((fun x : ℝ => z⁻¹*x) ⁻¹' (Exact 2)ᶜ) = 0 := by
    rw [Real.volume_preimage_mul_left (inv_ne_zero hz),two_full,mul_zero]
  apply measure_mono_null _ (measure_union_null two_full hh)
  intro x hx
  by_cases he : x ∈ Exact 2
  · right
    intro hi
    apply hx
    refine ⟨he,?_⟩
    rw [div_eq_mul_inv,← inv_inv z,← mul_inv]
    exact class_inv (finite_class le_rfl) hi
  exact Or.inl he

end Sumsets.MulGrid
