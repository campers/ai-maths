module

public import SpectrumContinuous

/-! The level cP = 1/80 has an open neighbourhood satisfying every inequality of Lemma 7. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.AllDegrees
open Polynomial Sumsets.Spectra.Three Sumsets.Spectra.Three.Family

variable {d : ℝ} {n : ℕ}


theorem large_time (h : d ∈ domain) (hn : 1 ≤ n) (ht : 9/4+1/40 ≤ first.t d n) :
    1/75 < mass n d := by
  rw [mass,height,div_mul_eq_mul_div,lt_div_iff₀ (strip_rp h n)]
  have hz : first.z = 9/4 := rfl
  have hp := mul_le_mul_of_nonneg_left (strip_two h hn)
    (show 0 ≤ first.t d n-first.z by linarith only [ht,hz])
  linarith only [hp,(strip_r h n).2,ht,hz]

theorem left_mass (hn : 1 ≤ n) : 1/75 < mass n first.low := by
  apply large_time left_end hn
  cases n with
  | zero => omega
  | succ k => exact (left_ratio k).le

theorem window_of_mass (hd : d ∈ Ioo first.low first.D) (hn : 1 ≤ n)
    (hm : mass n d ∈ Ioo (1/100) (1/75)) : Window first d (height n d) n := by
  have h : d ∈ domain := Ioo_subset_Icc_self hd
  have hp := strip_pp h n
  have hc : 0 < height n d :=
    pos_of_mul_pos_left (lt_trans (by norm_num : (0:ℝ) < 1/100) hm.1) hp.le
  have hs : first.g / height n d < 2 * first.P d n := by
    rw [div_lt_iff₀ hc]
    have hl : 1/100 < height n d * first.P d n := hm.1
    linarith only [hl,show first.g = 1/60 by rfl]
  refine ⟨Or.inl rfl,hn,hd.1,hd.2,?_,?_,rfl,?_,?_,?_⟩
  · exact sub_pos.mp ((div_pos_iff_of_pos_right (strip_rp h n)).mp hc)
  · exact le_of_not_gt fun he => (large_time h hn he.le).not_ge hm.2.le
  · rw [le_div_iff₀ hc]
    have hu : height n d * first.P d n < 1/75 := hm.2
    linarith only [hu,show first.g = 1/60 by rfl]
  · exact hs.le.trans (mul_le_mul_of_nonneg_right (by norm_num [first,ell,len]) hp.le)
  exact hs.trans (mul_lt_mul_of_pos_right (strip_r h n).1 hp)

theorem interval (hn : 1 ≤ n) :
    ∃ l u : ℝ, l < u ∧ ∀ d ∈ Ioo l u, Window first d (height n d) n := by
  obtain ⟨d,hd,hdm⟩ := intermediate_value_Ioo' ends.le (cont_mass n)
    (show (1/80:ℝ) ∈ Ioo (mass n first.D) (mass n first.low) from
      ⟨(right_mass n).trans (by norm_num),lt_trans (by norm_num) (left_mass hn)⟩)
  have ht := (cont_mass n).continuousAt (Icc_mem_nhds hd.1 hd.2)
  have hh : Ioo (1/100) (1/75) ∈ 𝓝 (mass n d) := by
    rw [hdm]; exact Ioo_mem_nhds (by norm_num) (by norm_num)
  obtain ⟨l,u,hl,ho⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem (Ioo_mem_nhds hd.1 hd.2) (ht.preimage_mem_nhds hh))
  exact ⟨l,u,hl.1.trans hl.2, fun _ hv => window_of_mass (ho hv).1 hn (ho hv).2⟩

end Sumsets.Spectra.AllDegrees
