module

public import SpectrumPast

/-! Take the tolerance to zero for each fixed number of predecessors, then take the supremum. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Duo

variable {W x y a b u v r t d g s e l M : ℝ} {T L S U : ℕ → ℝ}

theorem prefix_limit (hx : x < y) (hw : x < W) (a b : ℝ) (k : ℕ) :
    Tendsto (fun ε : ℝ => partialCost (W+ε) x y (a-ε) (b+ε) k)
      (𝓝[>] 0) (𝓝 (partialCost W x y a b k)) := by
  have he : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ha := (show Tendsto (fun ε : ℝ => a-ε) (𝓝[>] 0) (𝓝 a) by
    simpa only [sub_zero] using he.const_sub a)
  have hb : Tendsto (fun ε : ℝ => b+ε) (𝓝[>] 0) (𝓝 b) := by
    simpa only [add_zero] using he.const_add b
  have hl : Tendsto (fun ε : ℝ => W+ε-x) (𝓝[>] 0) (𝓝 (W-x)) := by
    simpa only [add_zero] using (he.const_add W).sub_const x
  have hc (j : ℕ) : Tendsto (fun ε : ℝ => history (W+ε) x y (a-ε) (b+ε) j)
      (𝓝[>] 0) (𝓝 (history W x y a b j)) := by
    induction j with
    | zero => simp only [history]; exact tendsto_const_nhds
    | succ j ih =>
      simp only [history]
      exact ((ha.mul ih).div hl (sub_pos.mpr hw).ne').max
        (((ha.mul ih).sub hb).div tendsto_const_nhds (sub_pos.mpr hx).ne')
  induction k with
  | zero => simpa only [partialCost,Finset.range_zero,Finset.sum_empty,mul_zero,add_zero] using ha
  | succ j ih =>
    simp only [add_step]
    exact ih.add ((ha.const_add (x-1)).mul (hc (j+1)))

namespace Test
variable (h : Test W x y a b T L S U)
include h

theorem peak : ∃ g, High S g ∧ g ≤ 1 := by
  obtain ⟨t,ht⟩ := (show ∃ t, Low (fun i => -S i) t from
    ⟨_,Record.low_of_bounds (a:=-1) (b:=0) (fun i => neg_le_neg (h.band i).2)
      (fun i => neg_nonpos.mpr (h.band i).1)⟩)
  have hf : High S (-t) := by
    constructor
    · intro b hb
      filter_upwards [ht.1 (-b) (by linarith only [hb])] with n hn
      linarith only [hn]
    intro b hb
    exact (ht.2 (-b) (by linarith only [hb])).mono (fun i hi => by
      change -S i < -b at hi
      linarith only [hi])
  refine ⟨_,hf,le_of_not_gt fun hg => ?_⟩
  obtain ⟨i,hi⟩ := (hf.2 1 hg).exists
  exact hi.not_ge (h.band i).2

theorem to_left (hg : High S g) (k : ℕ) : partialCost W x y a b k ≤ g := by
  have he : Tendsto (fun ε : ℝ => g+ε) (𝓝[>] 0) (𝓝 g) := by
    simpa only [add_zero] using (show Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) from
      nhdsWithin_le_nhds).const_add g
  apply le_of_tendsto_of_tendsto (prefix_limit h.ok.xy h.ok.xw a b k) he
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds h.ok.ap)] with ε he he'
  change 0 < ε at he
  change ε < a at he'
  have hp := (sub_pos.mpr he').le
  have hs : a-ε < a := sub_lt_self _ he
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((h.floor _ hp hs).and
    (h.high.1 _ (lt_add_of_pos_right W he)))
  obtain ⟨M,hM⟩ := eventually_atTop.mp (h.cost_floor hp hs)
  obtain ⟨n,hn,hg',h₁⟩ := ((h.visits.2 _ (lt_add_of_pos_right b he)).and_eventually
    ((hg.1 _ (lt_add_of_pos_right g he)).and (eventually_ge_atTop (N+M+k)))).exists
  have heq : n-k+k = n := Nat.sub_add_cancel (by omega)
  obtain ⟨R,hR,_,_,hr⟩ := h.backward (v:=b+ε) hp (h.ok.xw.trans (lt_add_of_pos_right W he))
    hN k (n-k) (by omega) (by rw [heq];exact hn.le)
  rw [heq] at hr
  exact le_trans (le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr (hM (n-k) (by omega))) hR.le)) (hr.trans hg')

theorem peak_cost (hg : High S g) : visitCost W x y a b ≤ g :=
  csSup_le (Set.range_nonempty _) (by rintro _ ⟨k,rfl⟩; exact h.to_left hg k)

end Test
end Sumsets.Spectra.Duo
