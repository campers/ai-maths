module

public import ProductDistance

/-! Discard children meeting a closed null set. The loss is negligible at large scales. -/

public section
noncomputable section
open Set Filter
open scoped Topology
namespace Sumsets.MulGrid
open Sumsets.Sieve Sumsets.Node

open MeasureTheory
open scoped ENNReal
variable {P c l : ℝ} {X : Box} {H : Set ℝ}

theorem few_hits (hl : 0 < X.l) (hc : IsClosed H) (hnull : volume H = 0) :
    ∀ᶠ P : ℝ in atTop, ∀ s : Finset ℚ,
      (∀ q ∈ s, ∃ i ∈ Region P c l, (i.2:ℝ)/i.1 = (q:ℝ)) →
      (∀ q ∈ s, ∃ x ∈ X.body ∩ H, |x-(q:ℝ)| ≤ 1/(16*P^2)) →
      (s.card:ℝ) < X.l*P^2/524288 := by
  have hz : volume (X.body ∩ H) = 0 := measure_mono_null inter_subset_right hnull
  obtain ⟨U,hU,hopen,hvol⟩ := (X.body ∩ H).exists_isOpen_lt_of_lt
    (ENNReal.ofReal (X.l/4194304)) (hz.trans_lt (ENNReal.ofReal_pos.mpr (by positivity)))
  obtain ⟨δ,hδ,hth⟩ := (X.compact.inter_right hc).exists_thickening_subset_open hopen hU
  have ht := ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 2)).const_div_atTop 1).eventually
    (gt_mem_nhds hδ)
  filter_upwards [eventually_ge_atTop 1,ht] with P hp he
  change 1/P^(2:ℝ) < δ at he
  rw [Real.rpow_two] at he
  have hp' := zero_lt_one.trans_le hp
  intro s hs hh
  let B (i : Fin s.card) := Metric.ball (loc s i) (1/(16*P^2))
  have hb (i : Fin s.card) {x} (hx : x ∈ B i) : |x-loc s i| ≤ 1/(16*P^2) := by
    rw [← Real.dist_eq]
    exact (Metric.mem_ball.mp hx).le
  have hdis : Pairwise (Function.onFun Disjoint B) := by
    intro i j h
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hg := (apart h).trans (separated hp hs h (hb _ hx) (hb _ hy))
    norm_num at hg
  have hsub : (⋃ i, B i) ⊆ U := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨y,hy,hg⟩ := hh _ (s.orderEmbOfFin_mem rfl i)
    refine hth (Metric.mem_thickening_iff.mpr ⟨y,hy,?_⟩)
    rw [Real.dist_eq]
    apply lt_of_le_of_lt (abs_sub_le x (loc s i) y)
    rw [abs_sub_comm _ y]
    apply lt_of_le_of_lt (add_le_add (hb i hi) hg)
    apply lt_of_le_of_lt _ he
    field_simp
    norm_num
  have hm := (measure_mono hsub).trans_lt hvol
  rw [measure_iUnion hdis (fun _ => measurableSet_ball),tsum_fintype] at hm
  simp only [B,Real.volume_ball,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hm
  have h := (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < X.l/4194304)).mp hm
  field_simp at h ⊢
  linarith

theorem keep (hl : 0 < X.l) (hc : IsClosed H) (hnull : volume H = 0) :
    ∀ᶠ P : ℝ in atTop, ∀ s : Finset ℚ, X.l*P^2/262144 < s.card →
      (∀ q ∈ s, ∃ i ∈ Region P c l, (i.2:ℝ)/i.1 = (q:ℝ)) →
      ∃ t ⊆ s, X.l*P^2/524288 ≤ t.card ∧
        ∀ q ∈ t, ∀ x ∈ X.body, |x-(q:ℝ)| ≤ 1/(16*P^2) → x ∉ H := by
  classical
  filter_upwards [few_hits (c := c) (l := l) hl hc hnull] with P he
  intro s hs hq
  let bad := fun q : ℚ => ∃ x ∈ X.body ∩ H, |x-(q:ℝ)| ≤ 1/(16*P^2)
  have h := he (s.filter bad) (fun q h => hq q (Finset.mem_filter.mp h).1)
    (fun _ h => (Finset.mem_filter.mp h).2)
  refine ⟨s.filter (fun q => ¬bad q),Finset.filter_subset _ _,?_,?_⟩
  · have hsum := congrArg (fun k : ℕ => (k:ℝ)) (Finset.card_filter_add_card_filter_not (s := s) bad)
    simp only [Nat.cast_add] at hsum
    linarith only [hs,h,hsum]
  intro q heq x hx hxe hm
  exact (Finset.mem_filter.mp heq).2 ⟨x,⟨hx,hm⟩,hxe⟩

end Sumsets.MulGrid
