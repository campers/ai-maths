module

public import WideTree

/-! Critical Hausdorff measure. A code at every node supplies a lower bound,
which grows under subdivision into disjoint children. -/

public section
noncomputable section
open Set MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal MeasureTheory
namespace Sumsets.Window
open Node

variable (t : Window) (c : Node)

private theorem decode_dist (u v : Param) {x y : ℝ}
    (hx : t.follows c u x) (hy : t.follows c v y) :
    |u.val / (67108864*c.Q^t.b) - v.val / (67108864*c.Q^t.b)| ≤ |x-y| ^ (t.w/t.b)⁻¹ := by
  have hq := c.positive
  have hp := t.loss_pos
  have he := Real.rpow_le_rpow (by positivity) (t.decode_bound c u v hx hy)
    (inv_nonneg.mpr hp.le)
  rw [Real.rpow_rpow_inv (by positivity) hp.ne', Real.mul_rpow (by norm_num) (abs_nonneg _)] at he
  have hc : (67108864 : ℝ) ^ (t.w/t.b)⁻¹ ≤ 67108864 :=
    Real.rpow_le_self_of_one_le (by norm_num) (inv_le_one_of_one_le₀ t.loss_ge_one)
  rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < 67108864*c.Q^t.b),
    mul_comm (67108864 : ℝ), div_mul_eq_div_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 67108864)]
  apply he.trans
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left hc (by positivity)

theorem mass_lower :
    ENNReal.ofReal ((1/67108864) / c.Q^t.b) ≤ μH[(t.w/t.b)⁻¹] (t.body c) := by
  choose z hz using t.coded c
  let f (x : ℝ) := (Function.invFun z x).val / (67108864*c.Q^t.b)
  have hq := c.positive
  have hp := t.loss_pos
  have hf (u : Param) : f (z u) = u.val / (67108864*c.Q^t.b) := by
    have h := hz (Function.invFun z (z u))
    rw [Function.invFun_eq (f := z) (b := z u) ⟨u,rfl⟩] at h
    have he := t.decode_dist c _ _ h (hz u)
    rw [sub_self, abs_zero, Real.zero_rpow (by positivity : (t.w/t.b)⁻¹ ≠ 0)] at he
    exact sub_eq_zero.mp (abs_nonpos_iff.mp he)
  have hs : Set.range z ⊆ t.body c := by
    rintro _ ⟨u,rfl⟩
    exact t.follows_in c (hz u)
  have hc : Ico 0 ((1/67108864) / c.Q^t.b) ⊆ f '' Set.range z := by
    intro x hx
    have hl : 0 ≤ x * (67108864*c.Q^t.b) := mul_nonneg hx.1 (by positivity)
    have hu : x * (67108864*c.Q^t.b) < 1 := by
      apply (lt_div_iff₀ (by positivity : 0 < 67108864*c.Q^t.b)).mp
      rw [div_mul_eq_div_div]
      exact hx.2
    let u : Param := ⟨_,hl,hu⟩
    refine ⟨z u,⟨u,rfl⟩,?_⟩
    rw [hf]
    exact mul_div_cancel_right₀ x (by positivity : 67108864*c.Q^t.b ≠ 0)
  let d : ℝ≥0 := ⟨(t.w/t.b)⁻¹, by positivity⟩
  have hd : 0 < d := show (0 : ℝ) < (t.w/t.b)⁻¹ by positivity
  have he : (d : ℝ) = (t.w/t.b)⁻¹ := rfl
  have hm : HolderOnWith 1 d f (Set.range z) := by
    rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩
    rw [hf, hf, edist_dist, edist_dist, he, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (inv_nonneg.mpr hp.le),
      ENNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (t.decode_dist c u v (hz u) (hz v))
  have h := (measure_mono hc).trans
    (hm.hausdorffMeasure_image_le hd (show (0 : ℝ) ≤ 1 by norm_num))
  apply le_trans _ (measure_mono hs)
  simpa [hausdorffMeasure_real, Real.volume_Ico, he] using h

theorem disjoint_bands {i j : Fin (t.N c)} (h : i ≠ j) :
    Disjoint ((t.child c i).band t.w) ((t.child c j).band t.w) := by
  apply disjoint_left.mpr
  intro x hx hy
  have hh := (t.far c h).trans (t.separate c h hx hy)
  rw [sub_self, abs_zero,mul_zero] at hh
  norm_num at hh

theorem weight_growth :
    256 ≤ ∑ i : Fin (t.N c), c.Q^t.b / (t.child c i).Q^t.b := by
  have hp := c.positive
  have hr := t.Rpos c
  calc
    _ ≤ ∑ _i : Fin (t.N c), c.Q^t.b / (t.R c)^t.b := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← mul_div_assoc, le_div_iff₀ (by positivity)]
      exact t.allowance c
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      have := (t.child c i).positive
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (Real.rpow_le_rpow (by positivity) (t.upper c i) t.bpos.le)

theorem child_body (i : Fin (t.N c)) : t.body (t.child c i) ⊆ t.body c := by
  intro x hx
  apply mem_iInter.mpr
  intro n
  cases n with
  | zero =>
    exact t.subband c i (mem_iInter.mp hx 0)
  | succ n =>
    rw [stage]
    exact mem_iUnion.mpr ⟨i,mem_iInter.mp hx n⟩

private theorem increase_mass {K : ℝ} (hk : 0 ≤ K)
    (h : ∀ d : Node, ENNReal.ofReal (K / d.Q^t.b) ≤ μH[(t.w/t.b)⁻¹] (t.body d)) :
    ENNReal.ofReal ((K * (256)) / c.Q^t.b) ≤ μH[(t.w/t.b)⁻¹] (t.body c) := by
  have hp := c.positive
  have hs : (K * (256)) / c.Q^t.b ≤ ∑ i : Fin (t.N c), K / (t.child c i).Q^t.b := by
    rw [mul_comm K, mul_div_assoc]
    apply (mul_le_mul_of_nonneg_right (t.weight_growth c) (div_nonneg hk (by positivity))).trans
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    have := (t.child c i).positive
    field_simp
    exact le_rfl
  have hd : Pairwise (Function.onFun Disjoint (fun i : Fin (t.N c) => t.body (t.child c i))) := by
    intro i j hij
    exact (t.disjoint_bands c hij).mono (iInter_subset _ 0) (iInter_subset _ 0)
  have hm := measure_iUnion (μ := μH[(t.w/t.b)⁻¹]) hd fun i => (t.compact_body (t.child c i)).measurableSet
  rw [tsum_fintype] at hm
  have he := ENNReal.ofReal_le_ofReal hs
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => div_nonneg hk (by have := (t.child c i).positive; positivity))] at he
  apply he.trans
  refine (Finset.sum_le_sum (fun i _ => h (t.child c i))).trans ?_
  rw [← hm]
  exact measure_mono (iUnion_subset fun i => t.child_body c i)

open Filter

/-- Every subtree has infinite Hausdorff measure at the critical exponent. -/
theorem mass : μH[(t.w/t.b)⁻¹] (t.body c) = ∞ := by
  have hall (n : ℕ) (d : Node) :
      ENNReal.ofReal ((1/67108864 * (256)^n) / d.Q^t.b) ≤ μH[(t.w/t.b)⁻¹] (t.body d) := by
    induction n generalizing d with
    | zero => simpa only [pow_zero,mul_one] using t.mass_lower d
    | succ n ih =>
      rw [pow_succ, ← mul_assoc]
      exact t.increase_mass d (by positivity) ih
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 256)
  have hh := (ht.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 67108864)).atTop_div_const (by have := c.positive; positivity : 0 < c.Q^t.b)
  apply top_unique
  exact le_of_tendsto (ENNReal.tendsto_ofReal_atTop.comp hh) (Eventually.of_forall fun n => hall n c)

end Sumsets.Window
