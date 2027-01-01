module

public import LinkCounts

/-! Hausdorff costs for infinitely many approximations in counted bands. -/

public section
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal Topology MeasureTheory
namespace Sumsets.Back

variable {C v α z X : ℝ} {Z : Set ℝ}

def patch (v X u : ℝ) : Set ℝ := {x | |x-u| ≤ 1/X^v}

theorem patch_diam (v X u : ℝ) :
    Metric.ediam (patch v X u) ≤ ENNReal.ofReal (2/X^v) := by
  refine Metric.ediam_le fun x hx y hy => ?_
  rw [edist_dist,Real.dist_eq]
  apply ENNReal.ofReal_le_ofReal
  have hy' : |y-u| ≤ 1/X^v := hy
  have hx' : |x-u| ≤ 1/X^v := hx
  rw [abs_sub_comm] at hy'
  linarith only [abs_sub_le x u y,hx',hy',show 2/X^v = 1/X^v+1/X^v by ring]

theorem big_dens (h : v ∈ RationalOrders z) (hv : 0 ≤ v) :
    ∃ᶠ q : ℚ in comap (fun q : ℚ => (q.den : ℝ)) atTop,
        |z-(q : ℝ)| ≤ 1/(q.den : ℝ)^v := by
  intro h'
  obtain ⟨s,hs,hss⟩ := h'
  obtain ⟨M,hM⟩ := mem_atTop_sets.mp hs
  obtain ⟨n,hn⟩ := exists_nat_gt M
  apply (show {q : ℚ | |z-(q : ℝ)| ≤ 1/(q.den : ℝ)^v}.Infinite from h)
  apply (finite_near z n).subset
  intro q hq
  refine ⟨le_trans hq (div_le_self zero_le_one (Real.one_le_rpow (den q) hv)),?_⟩
  by_contra! hg
  exact hss (a := q) (hM (q.den : ℝ) (hn.le.trans (by exact_mod_cast hg.le))) hq

theorem covered (hz : z ∈ Z) (hv : 2 < v) (ho : v ∈ RationalOrders z)
    {ε : ℝ≥0∞} (h : ∀ᶠ X : ℝ in atTop, ENNReal.ofReal (2/X^v) ≤ ε) :
    ∃ j : ℕ, ENNReal.ofReal (2/((2:ℝ)^j)^v) ≤ ε ∧ ∃ u ∈ Band Z (2^j), z ∈ patch v (2^j) u := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 h
  have hh := (tendsto_rpow_atTop (sub_pos.mpr hv)).eventually (eventually_ge_atTop 4)
  have hu := hh.and (eventually_ge_atTop (2*M))
  have ht : Tendsto (fun q : ℚ => (q.den : ℝ)) (comap _ atTop) atTop :=
    tendsto_comap
  obtain ⟨q,hq,hd,hl⟩ := ((big_dens ho (by linarith)).and_eventually (ht.eventually hu)).exists
  obtain ⟨j,h₁,h₂⟩ := exists_nat_pow_near (den q) (by norm_num : (1:ℝ)<2)
  rw [pow_succ'] at h₂
  have hp := pos q
  have hg : 4*(q.den : ℝ)^2 ≤ (q.den : ℝ)^v := by
    change 4 ≤ (q.den : ℝ)^(v-2) at hd
    rwa [Real.rpow_sub hp,Real.rpow_two,le_div_iff₀ (by positivity)] at hd
  refine ⟨j,hM _ (by linarith),q,⟨z,hz,q,rfl,h₁,h₂,?_⟩,?_⟩
  · exact hq.trans (one_div_le_one_div_of_le (by positivity) hg)
  · exact hq.trans (one_div_le_one_div_of_le (by positivity)
      (Real.rpow_le_rpow (by positivity) h₁ (by linarith)))

theorem band_cost {d : ℝ} (hd : 0 ≤ d) (hx : 0 < X) (hb : Count (Band Z X) (C*X^α))
    {ε : ℝ≥0∞} (he : ENNReal.ofReal (2/X^v) ≤ ε) :
    OuterMeasure.mkMetric'.pre (fun s : Set ℝ => Metric.ediam s ^ d) ε
      (⋃ u ∈ Band Z X, patch v X u) ≤ ENNReal.ofReal (C*X^α*(2/X^v)^d) := by
  let μ := OuterMeasure.mkMetric'.pre (fun s : Set ℝ => Metric.ediam s ^ d) ε
  obtain ⟨f,hf,hc⟩ := hb.size
  have hh (u : ℝ) : μ (patch v X u) ≤ ENNReal.ofReal ((2/X^v)^d) := by
    refine (OuterMeasure.mkMetric'.pre_le ((patch_diam v X u).trans he)).trans ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hd]
    exact ENNReal.rpow_le_rpow (patch_diam v X u) hd
  rw [← hf]
  apply (measure_biUnion_finset_le f (patch v X)).trans
  apply le_trans (Finset.sum_le_sum (fun u _ => hh u))
  rw [Finset.sum_const,nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hc (by positivity))

theorem budget {d : ℝ} (hc : 0 ≤ C) (h : α < v*d) :
    ∑' j : ℕ, ENNReal.ofReal (C*((2:ℝ)^j)^α*(2/((2:ℝ)^j)^v)^d) < ∞ := by
  let r := (2:ℝ)^(α-v*d)
  have h₁ : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr h)
  have he (j : ℕ) : C*((2:ℝ)^j)^α*(2/((2:ℝ)^j)^v)^d = C*2^d*r^j := by
    unfold r
    rw [← Real.rpow_mul_natCast (by norm_num),mul_comm (α-v*d),
      Real.rpow_natCast_mul (by norm_num),Real.rpow_sub (by positivity),
      Real.rpow_mul (by positivity),Real.div_rpow (by norm_num) (by positivity)]
    ring
  simp_rw [he,ENNReal.ofReal_mul (by positivity : 0 ≤ C*2^d),
    ENNReal.ofReal_pow (by unfold r; positivity : 0 ≤ r)]
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.inv_lt_top.mpr
    (tsub_pos_of_lt (ENNReal.ofReal_lt_one.mpr h₁)))

theorem band_dim (hv : 2 < v) (hc : 0 ≤ C)
    (hb : ∀ j : ℕ, Count (Band Z (2^j)) (C*((2:ℝ)^j)^α)) :
    dimH {z ∈ Z | v ∈ RationalOrders z} ≤ ENNReal.ofReal (α/v) := by
  have hv' : 0 < v := by linarith
  apply dimH_le
  intro d hd
  by_contra! hg
  have ha : α < v*d := by
    rw [mul_comm,← div_lt_iff₀ hv']
    exact (ENNReal.ofReal_le_coe.mp hg.le).lt_of_ne
      (by intro he; rw [he, ENNReal.ofReal_coe_nnreal] at hg; exact hg.false)
  have hfin := budget hc ha
  apply hfin.ne
  apply top_unique
  rw [← hd,← Measure.toOuterMeasure_apply,hausdorffMeasure,Measure.mkMetric_toOuterMeasure]
  simp only [OuterMeasure.mkMetric,OuterMeasure.mkMetric',OuterMeasure.iSup_apply]
  refine iSup₂_le fun ε he => ?_
  have ht := ENNReal.tendsto_ofReal ((tendsto_rpow_atTop hv').const_div_atTop 2)
  rw [ENNReal.ofReal_zero] at ht
  let G := fun j : ℕ => if ENNReal.ofReal (2/((2:ℝ)^j)^v) ≤ ε then
    ⋃ u ∈ Band Z (2^j), patch v (2^j) u else ∅
  have hs : {z ∈ Z | v ∈ RationalOrders z} ⊆ ⋃ j : ℕ, G j := by
    rintro z ⟨hz,ho⟩
    obtain ⟨j,hj,u,hu,hz'⟩ := covered hz hv ho (ht.eventually (ge_mem_nhds he))
    refine mem_iUnion.mpr ⟨j,?_⟩
    rw [show G j = _ from ite_eq_left hj]
    exact mem_iUnion₂.mpr ⟨u,hu,hz'⟩
  apply (measure_mono hs).trans
  apply (measure_iUnion_le G).trans
  apply tsum_le_tsum
  intro j
  dsimp only [G]
  split
  next hj => exact band_cost d.coe_nonneg (by positivity) (hb j) hj
  next => simp

theorem dim_by {ι : Type} [Countable ι] {A : ℝ≥0∞} (S : ι → Set ℝ)
    (hs : ∀ z ∈ Z, ∃ i, z ∈ S i) (h : ∀ i, dimH (S i) ≤ A) : dimH Z ≤ A := by
  have hZ : Z ⊆ ⋃ i, S i := fun z hz => mem_iUnion.mpr (hs z hz)
  apply (dimH_mono hZ).trans
  rw [dimH_iUnion]
  exact iSup_le h

theorem high_dim (hv : 2 < v) : dimH {z | v ∈ RationalOrders z} ≤ ENNReal.ofReal (2/v) := by
  apply dim_by (fun m : ℕ => {z ∈ {x : ℝ | |x| ≤ m+1} | v ∈ RationalOrders z})
  · intro z hz
    obtain ⟨m,hm⟩ := exists_nat_gt |z|
    exact ⟨m,show |z| ≤ (m:ℝ)+1 by linarith,hz⟩
  · intro m
    exact band_dim hv (by positivity) (fun _ => band_trivial (one_le_pow₀ (by norm_num))
      (M := m+1) (by simp) (fun _ hz => hz))

end Sumsets.Back
