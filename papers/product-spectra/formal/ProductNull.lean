module

public import SumsetCriterion
public import Farey

/-! A pointwise inverse distance estimate rules out σ-finite Hausdorff measure. -/

public section
open Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal MeasureTheory
namespace Sumsets.MulGrid
open Sumsets.Node

/-- Real parameter values in a chosen part of the code that land in a given set. -/
private def pull (f : Param → ℝ) (U : Set Param) (A : Set ℝ) : Set ℝ :=
  {x | ∃ u ∈ U, f u ∈ A ∧ u.val = x}

/-- Pull back a Hausdorff cover at one radius. Neither the parameter set nor
the covering sets need to be measurable. -/
private theorem pull_bound {d δ : ℝ} (hd : 0 ≤ d) (hδ : 0 < δ)
    (f : Param → ℝ) (U : Set Param) (A : Set ℝ) {c : ℝ≥0} (hc : 0 < c)
    (h : ∀ u ∈ U, ∀ v : Param, |f u - f v| ≤ δ →
      |u.val - v.val| ≤ (c : ℝ) * |f u - f v| ^ d) :
    volume (pull f U A) ≤ (c : ℝ≥0∞) * μH[d] A := by
  have hc' : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hc.ne'
  simp only [hausdorffMeasure_apply, ENNReal.mul_iSup,
    ENNReal.mul_iInf_of_ne hc' ENNReal.coe_ne_top, ← ENNReal.tsum_mul_left]
  refine le_iSup₂_of_le (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ) ?_
  refine le_iInf fun t => le_iInf fun ht => le_iInf fun hr => ?_
  have hs : pull f U A ⊆ ⋃ n, pull f U (t n) := by
    rintro _ ⟨u, hu, hA, rfl⟩
    obtain ⟨n, hn⟩ := mem_iUnion.mp (ht hA)
    exact mem_iUnion.mpr ⟨n, u, hu, hn, rfl⟩
  refine (measure_mono hs).trans ((measure_iUnion_le _).trans (tsum_le_tsum fun n => ?_))
  refine (Real.volume_le_diam _).trans (Metric.ediam_le_iff.mpr ?_)
  rintro _ ⟨u, hu, hfu, rfl⟩ _ ⟨v, _, hfv, rfl⟩
  have huv := Metric.edist_le_ediam_of_mem hfu hfv
  have hclose := huv.trans (hr n)
  rw [edist_dist, Real.dist_eq, ENNReal.ofReal_le_ofReal_iff hδ.le] at hclose
  refine le_iSup_of_le (show (t n).Nonempty from ⟨_, hfu⟩) ?_
  refine le_trans ?_ (mul_le_mul_right (ENNReal.rpow_le_rpow huv hd) (c : ℝ≥0∞))
  rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hd, ENNReal.coe_nnreal_eq,
    ← ENNReal.ofReal_mul (NNReal.coe_pos.mpr hc).le]
  exact ENNReal.ofReal_le_ofReal (h u hu v hclose)

/-- A set of finite Hausdorff measure is reached by a null set of parameters. -/
private theorem pull_null {d : ℝ} (hd : 0 ≤ d) (f : Param → ℝ)
    (h : ∀ u, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ v : Param,
      |f u - f v| < δ → |u.val - v.val| ≤ ε * |f u - f v| ^ d)
    {A : Set ℝ} (hA : μH[d] A ≠ ∞) : volume (pull f univ A) = 0 := by
  by_contra hpos
  obtain ⟨c, hc, hlt⟩ := ENNReal.exists_nnreal_pos_mul_lt hA hpos
  let U (n : ℕ) : Set Param := {u | ∀ v : Param, |f u - f v| ≤ 1 / (n + 1 : ℝ) →
    |u.val - v.val| ≤ (c : ℝ) * |f u - f v| ^ d}
  have hmono : Monotone (fun n => pull f (U n) A) := by
    intro n m hnm
    rintro _ ⟨u, hu, hfu, rfl⟩
    refine ⟨u, ?_, hfu, rfl⟩
    intro v hv
    exact hu v (hv.trans (one_div_le_one_div_of_le (by positivity)
      (add_le_add_left (Nat.cast_le.mpr hnm) 1)))
  have hs : pull f univ A ⊆ ⋃ n, pull f (U n) A := by
    rintro _ ⟨u, _, hfu, rfl⟩
    obtain ⟨δ, hδ, hu⟩ := h u c (NNReal.coe_pos.mpr hc)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    exact mem_iUnion.mpr ⟨n, u, fun v hv => hu v (hv.trans_lt hn), hfu, rfl⟩
  apply hlt.not_ge
  apply (measure_mono hs).trans
  rw [hmono.measure_iUnion]
  exact iSup_le fun n => pull_bound hd (show 0 < 1 / (n + 1 : ℝ) by positivity)
    f (U n) A hc fun _ hu => hu

/-- A code of the unit interval with a pointwise little-o inverse estimate
forces an infinite-measure member in every countable cover of its range. -/
theorem code_large {d : ℝ} {S : Set ℝ} (hd : 0 ≤ d) (f : Param → ℝ) (hf : ∀ u, f u ∈ S)
    (h : ∀ u, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ v : Param,
      |f u - f v| < δ → |u.val - v.val| ≤ ε * |f u - f v| ^ d) :
    ∀ A : ℕ → Set ℝ, S ⊆ ⋃ n, A n → ∃ n, μH[d] (A n) = ∞ := by
  intro A hA
  by_contra! hfin
  have hs : Ico (0 : ℝ) 1 ⊆ ⋃ n, pull f univ (A n) := by
    intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hA (hf ⟨x, hx⟩))
    exact mem_iUnion.mpr ⟨n, ⟨x, hx⟩, mem_univ _, hn, rfl⟩
  have hz := measure_mono_null hs (measure_iUnion_null fun n => pull_null hd f h (hfin n))
  simp [Real.volume_Ico] at hz

end Sumsets.MulGrid
