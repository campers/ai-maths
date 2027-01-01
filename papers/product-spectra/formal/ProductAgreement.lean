module

public import ProductProblem
public import TripleSums

/-! Away from zero the two operations have exactly the same range. -/

public section
noncomputable section
open Set Filter
open scoped Topology
namespace Sumsets.MulGrid
open scoped Pointwise ENNReal MeasureTheory

variable {r s z : ℝ} {A B : Set ℝ}

theorem ordered_eq (hr : 2 ≤ r) (hs : r ≤ s) :
    Exact r * Exact s = (Exact r + Exact s) \ {0} := by
  apply compl_injective
  rw [compl_sdiff,((product_criterion r hr).1 s hs).1,((membership r hr).1 s hs).1]

theorem infinite_eq (hr : 2 ≤ r) :
    Exact r * {x | Liouville x} = (Exact r + {x | Liouville x}) \ {0} := by
  apply compl_injective
  rw [compl_sdiff,(product_criterion r hr).2.1,(membership r hr).2.1]

theorem product_agreement : ProductAgreement := by
  intro A B ha hb
  rcases ha with ⟨r,hr,rfl⟩|rfl <;> rcases hb with ⟨s,hs,rfl⟩|rfl
  · rcases le_total r s with h | h
    · exact ordered_eq hr h
    rw [mul_comm,add_comm]
    exact ordered_eq hs h
  · exact infinite_eq hr
  · rw [mul_comm,add_comm]
    exact infinite_eq hs
  · rw [two_liouville,two_infinite]
    ext x
    simp

theorem unequal_eq (hr : 2 ≤ r) (hs : r < s) :
    Exact r * Exact s = Exact r + Exact s := by
  apply compl_injective
  rw [((product_criterion r hr).1 s hs.le).1,((membership r hr).1 s hs.le).1]
  apply union_eq_self_of_subset_left
  rw [singleton_subset_iff]
  obtain ⟨t,ht,ht'⟩ := exists_between hs
  have hp : 0 < t := by linarith
  obtain ⟨K,hk,hk'⟩ := exists_between (sub_pos.mpr ((one_lt_div hp).mpr ht'))
  refine ⟨t,K,ht,hk,?_,zero_blocks hk⟩
  rw [mul_comm,← lt_div_iff₀ hp]
  linarith

theorem finite_infinite_eq (hr : 2 ≤ r) :
    Exact r * {x | Liouville x} = Exact r + {x | Liouville x} := by
  apply compl_injective
  rw [(product_criterion r hr).2.1,(membership r hr).2.1]
  exact union_eq_self_of_subset_left (singleton_subset_iff.mpr
    ⟨r+1,1,by linarith,zero_lt_one,zero_blocks zero_lt_one⟩)

theorem product_classification : ProductClassification := by
  intro r hr
  obtain ⟨hr',hu,hf,hi,hm⟩ := classification r hr
  rw [finite_infinite_eq hr,ordered_eq hr le_rfl,hr']
  refine ⟨by ext x; simp,?_,?_,hi,hm⟩
  · intro s hs h
    rw [unequal_eq hr hs,hu s hs h]
  · intro s hs
    rw [unequal_eq hr (by nlinarith : r < s)]
    exact hf s hs

theorem seven_product :
    dimH ((Exact 2 * Exact 7)ᶜ) = (1:ℝ≥0∞)/6 := by
  rw [unequal_eq le_rfl (by norm_num : (2:ℝ) < 7),seven_exact]

theorem thirty_product :
    dimH ((Exact 2 * Exact 30)ᶜ) = (169:ℝ≥0∞)/225 := by
  rw [unequal_eq le_rfl (by norm_num : (2:ℝ) < 30),thirty_exact]

theorem limit_finite (hr : 2 ≤ r) :
    Tendsto (fun s : ℝ => dimH ((Exact r * Exact s)ᶜ)) atTop (𝓝 (ENNReal.ofReal (2/r))) := by
  rw [tendsto_order]
  constructor
  · intro d hd
    rw [← (product_classification r hr).2.2.2.1,ray_union hr,dimH_iUnion] at hd
    obtain ⟨n,hn⟩ := lt_iSup_iff.mp hd
    filter_upwards [eventually_ge_atTop (r+(n:ℝ))] with s hs
    exact hn.trans_le (dimH_mono (ray_mono hr (by simp) hs))
  · intro d hd
    filter_upwards [eventually_ge_atTop r] with s hs
    exact (strict_bound hr hs).trans hd

theorem sharp_family : SharpFamily := by
  intro r hr
  exact ⟨all_from hr,finite_from hr,fun _ hs => strict_bound hr hs,limit_finite hr⟩

theorem common_products : CommonProducts := by
  have h : UniversalProducts = Exact 2 * {x | Liouville x} := by
    exact Subset.antisymm (fun _ hx => hx _ _ (finite_class le_rfl) liouville_class)
      (fun _ hx _ _ ha hb => least_pair le_rfl ha hb hx)
  rw [CommonProducts,h,finite_infinite_eq le_rfl,← universal_eq]
  refine ⟨rfl,rfl,common_sumset.2.1,common_sumset.2.2.1,?_⟩
  intro A B ha hb
  have he : UniversalSums ⊆ A * B := by
    rw [universal_eq,← finite_infinite_eq le_rfl]
    exact least_pair le_rfl ha hb
  exact MeasureTheory.measure_mono_null (compl_subset_compl.mpr he) common_sumset.2.2.1

end Sumsets.MulGrid
