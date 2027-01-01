module

public import ProductLevels
public import ProductFast

/-! A single Liouville obstruction and a dense Gδ of universal targets. -/

public section
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.MulGrid
open Sumsets.Back

variable {z r s u a w θ v : ℝ}

@[expose] def FreeAt (P t K : ℝ) :=
  {z : ℝ | ∀ q : ℚ, (q.den:ℝ) ≤ P^K → 1/(P*q.den)^t < |z-(q:ℝ)|}

theorem free_open {t K P : ℝ} (ht : 1 ≤ t) (hp : 2 ≤ P) :
    IsOpen (FreeAt P t K) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  let T := {q : ℚ | |z-(q:ℝ)| ≤ 1 ∧ (q.den:ℝ) ≤ P^K}
  have hT : T.Finite := (finite_near z ⌈P^K⌉₊).subset
    (fun q h => ⟨h.1,by exact_mod_cast h.2.trans (Nat.le_ceil _)⟩)
  have he : ∀ᶠ x : ℝ in 𝓝 z, ∀ q ∈ T, 1/(P*q.den)^t < |x-(q:ℝ)| := by
    rw [eventually_all_finite hT]
    intro q hq
    exact (show ContinuousAt (fun x : ℝ => |x-(q:ℝ)|) z by fun_prop).eventually
      (lt_mem_nhds (hz q hq.2))
  have hh : ∀ᶠ x : ℝ in 𝓝 z, |z-x| < 1/2 := by
    have hc : ContinuousAt (fun x : ℝ => |z-x|) z := by fun_prop
    exact hc.eventually (gt_mem_nhds (by simp))
  apply mem_of_superset (hh.and he)
  rintro x ⟨hx,hy⟩ q hq
  by_contra! h
  have h₀ : 2 ≤ P*q.den := hp.trans (le_mul_of_one_le_right (by linarith) (den q))
  have h₁ := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2)
    (h₀.trans (Real.self_le_rpow_of_one_le (by linarith) ht))
  exact (hy q ⟨by linarith only [abs_sub_le z x (q:ℝ),hx,h,h₁],hq⟩).not_ge h

theorem free_eq (hr : 2 ≤ r) :
    Exact r * {x | Liouville x} = ⋂ t : {q : ℚ // r < (q:ℝ)}, ⋂ k : ℕ, ⋂ n : ℕ,
      ⋃ P ∈ Ici ((n:ℝ)+2), FreeAt P t.val (k+1) := by
  ext z
  rw [← compl_compl (Exact r * _),worst_compl hr,mem_compl_iff]
  simp only [mem_iInter,mem_iUnion,mem_Ici]
  constructor
  · intro hn t k n
    by_contra! h
    apply hn
    refine ⟨t.val,k+1,t.property,by positivity,?_⟩
    filter_upwards [eventually_ge_atTop ((n:ℝ)+2)] with P hp
    specialize h P hp
    simp only [FreeAt,mem_ofPred_eq,not_forall,not_lt,exists_prop] at h
    exact h
  rintro h ⟨t,K,ht,hk,hb⟩
  obtain ⟨t',ht₁,ht₂⟩ := exists_rat_btwn ht
  obtain ⟨k,hk'⟩ := exists_nat_gt K
  obtain ⟨M,hM⟩ := eventually_atTop.1 hb
  obtain ⟨n,hn⟩ := exists_nat_gt M
  obtain ⟨P,hP,hf⟩ := h ⟨t',ht₁⟩ k n
  have hp : 1 ≤ P := by linarith only [hP,Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨q,hq,hq'⟩ := hM P (by linarith)
  have hh := Real.rpow_le_rpow_of_exponent_le hp (by linarith : K ≤ k+1)
  apply (hf q (hq.trans hh)).not_ge
  have hd := one_le_mul_of_one_le_of_one_le hp (den q)
  exact hq'.trans (one_div_le_one_div_of_le (by positivity)
    (Real.rpow_le_rpow_of_exponent_le hd ht₂.le))

theorem gdelta_worst (hr : 2 ≤ r) : IsGδ (Exact r * {x | Liouville x}) := by
  rw [free_eq hr]
  apply IsGδ.iInter
  intro t
  apply IsGδ.iInter
  intro k
  apply IsGδ.iInter_of_isOpen
  intro n
  apply isOpen_biUnion
  intro P hp
  exact free_open (by linarith [t.property]) (by
    rw [mem_Ici] at hp
    linarith [Nat.cast_nonneg (α := ℝ) n])

theorem universal_residual : UniversalProducts ∈ residual ℝ := by
  have hd : Dense UniversalProducts :=
    dense_of_ae (μ := volume) (p := fun z : ℝ => z ∈ UniversalProducts)
      (ae_iff.mpr common_products.2.2.2.1)
  exact residual_of_dense_Gδ (by rw [common_products.1];exact gdelta_worst le_rfl) hd

theorem infinite_targets : InfiniteTargets := by
  refine ⟨?_,by rw [common_products.1];exact gdelta_worst le_rfl,
    dense_of_mem_residual (inter_mem universal_residual eventually_residual_liouville)⟩
  obtain ⟨z,hz,h⟩ := common_fast_blocks
  refine ⟨z,hz,?_⟩
  intro r hr
  have hp : 0 < r := by linarith
  constructor
  · intro s hs
    constructor
    · intro hm
      by_contra! hh
      have he : r*(1+r) < s := by linarith
      have hu : ContinuousAt (fun t : ℝ => t*(1+t)) r := by fun_prop
      obtain ⟨t,ht,ht'⟩ := ((eventually_mem_nhdsWithin (s := Ioi r)).and
        ((hu.eventually (gt_mem_nhds he)).filter_mono nhdsWithin_le_nhds)).exists
      change r < t at ht
      have htp := hp.trans ht
      obtain ⟨K,hK,hK'⟩ := exists_between
        (show t < s/t-1 from (lt_sub_iff_add_lt).mpr
          ((lt_div_iff₀ htp).mpr (by change t*(1+t) < s at ht'; linarith)))
      have ha : z ∈ Obstruction r s := ⟨t,K,ht,htp.trans hK,by
        rw [mul_comm,← lt_div_iff₀ htp];linarith,h _ _ htp hK⟩
      exact (((product_criterion r hr).1 s hs).1.symm.subset (Or.inr ha)) hm
    intro h₁
    rcases eq_or_lt_of_le hs with he|he
    · rw [← he,(product_classification r hr).1]
      exact hz.irrational.ne_zero
    rw [(product_classification r hr).2.1 s he h₁]
    exact hz.irrational
  rw [← mem_compl_iff,worst_compl hr]
  exact ⟨r+1,r+2,by linarith,by linarith,h _ _ (by linarith) (by linarith)⟩

end Sumsets.MulGrid
