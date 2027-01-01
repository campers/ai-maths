module

public import ExactSums
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.NumberTheory.Transcendental.Liouville.Residual

/-! Common targets for all pairs, and the covering by any three classes. -/

public section
noncomputable section
open Set Filter
open scoped Pointwise
namespace Sumsets

theorem two_infinite :
    {x : ℝ | Liouville x} + {x : ℝ | Liouville x} = univ := by
  apply Set.eq_univ_of_forall
  intro z
  let f := Homeomorph.subLeft z
  have h := residual_of_dense_Gδ (IsGδ.setOfPred_liouville.preimage f.continuous)
    (dense_liouville.preimage f.isOpenMap)
  obtain ⟨x,hx,hy⟩ := (dense_of_mem_residual
    (Filter.inter_mem (show {x | Liouville x} ∈ residual ℝ from
      eventually_residual_liouville) h)).nonempty
  exact Set.mem_add.mpr ⟨x,hx,z-x,hy,add_sub_cancel _ _⟩

/-- The extreme pair is contained in every other ordered pair. -/
theorem smallest_pair {r : ℝ} {B : Set ℝ} (hr : 2 ≤ r)
    (hb : (∃ s : ℝ, r ≤ s ∧ B = Exact s) ∨ B = {x | Liouville x}) :
    Exact 2 + {x | Liouville x} ⊆ Exact r + B := by
  apply compl_subset_compl.mp
  rw [(membership 2 le_rfl).2.1]
  rcases hb with ⟨s,hs,rfl⟩ | rfl
  · rw [((membership r hr).1 s hs).1]
    rintro z ⟨t,K,ht,hk,_,hz⟩
    exact ⟨t,K,hr.trans_lt ht,hk,hz⟩
  · rw [(membership r hr).2.1]
    rintro z ⟨t,K,ht,hk,hz⟩
    exact ⟨t,K,hr.trans_lt ht,hk,hz⟩

theorem universal_eq : UniversalSums = Exact 2 + {x | Liouville x} := by
  apply Subset.antisymm
  · exact fun _ hz => hz _ _ (Or.inl ⟨2,le_rfl,rfl⟩) (Or.inr rfl)
  intro z hz A B ha hb
  rcases ha with ⟨r,hr,rfl⟩ | rfl <;> rcases hb with ⟨s,hs,rfl⟩ | rfl
  · rcases le_total r s with h | h
    · exact smallest_pair hr (Or.inl ⟨s,h,rfl⟩) hz
    · rw [add_comm]
      exact smallest_pair hs (Or.inl ⟨r,h,rfl⟩) hz
  · exact smallest_pair hr (Or.inr rfl) hz
  · rw [add_comm]
    exact smallest_pair hs (Or.inr rfl) hz
  · rw [two_infinite]
    trivial

theorem common_sumset : CommonSumset := by
  have h : MeasureTheory.volume (UniversalSumsᶜ) = 0 := by
    rw [universal_eq, ← MeasureTheory.hausdorffMeasure_real]
    simpa using (classification 2 le_rfl).2.2.2.2
  refine ⟨universal_eq,by rw [universal_eq,liouville_pair],h,?_⟩
  intro A B ha hb
  have hsub : UniversalSums ⊆ A + B := fun _ hz => hz A B ha hb
  exact MeasureTheory.measure_mono_null (compl_subset_compl.mpr hsub) h

theorem least_order {u r : ℝ} (hu : 2 ≤ u) (hr : u ≤ r) :
    Exact u ⊆ (ObstructionInf r)ᶜ := by
  intro z hz
  rintro ⟨t,K,ht,hk,h⟩
  have hp : 0 < t := by linarith
  have he := block_link le_rfl hp (div_pos hp (by linarith : 0 < K+1))
    (by rw [div_mul_eq_mul_div,div_lt_iff₀ (by linarith : 0 < K+1)]; linarith) h
  have hi := (finite_agreement hu ▸ hz : z ∈ W u).1
  exact (hr.trans_lt ht).not_ge ((show IsLUB (RationalOrders z) u from hz).1
    (Back.linked_order hp.le (by positivity) hi he))

theorem ordered_three {u r : ℝ} (hu : 2 ≤ u) (hr : u ≤ r) {Y : Set ℝ}
    (hs : (∃ s, r ≤ s ∧ Y = Exact s) ∨ Y = {x | Liouville x}) :
    Exact u + Exact r + Y = univ := by
  have hsub : Exact u ⊆ Exact r + Y := by
    intro z hz
    have hh := least_order hu hr hz
    obtain ⟨h,h₁,_⟩ := membership r (hu.trans hr)
    by_contra he
    rcases hs with ⟨s,h₂,rfl⟩|rfl
    · obtain ⟨t,K,ht,hk,_,hb⟩ :=
        (show z ∈ Obstruction r s from (h s h₂).1.subset he)
      exact hh ⟨t,K,ht,hk,hb⟩
    exact hh (h₁.subset he)
  rw [add_assoc]
  apply Set.eq_univ_of_forall
  intro z
  have hz : z ∈ Exact u + Exact u := by rw [(classification u hu).1]; trivial
  obtain ⟨x,hx,y,hy,he⟩ := Set.mem_add.mp hz
  exact Set.mem_add.mpr ⟨x,hx,y,hsub hy,he⟩

theorem finite_three {u r s : ℝ} (hu : 2 ≤ u) (hr : 2 ≤ r) (hs : 2 ≤ s) :
    Exact u + Exact r + Exact s = univ := by
  wlog h : u ≤ r generalizing u r
  · rw [add_comm (Exact u)]
    exact this hr hu (not_le.mp h).le
  rcases le_total r s with h₁|h₁
  · exact ordered_three hu h (Or.inl ⟨s,h₁,rfl⟩)
  rcases le_total u s with h₂|h₂
  · rw [add_right_comm]
    exact ordered_three hu h₂ (Or.inl ⟨r,h₁,rfl⟩)
  rw [add_right_comm,add_comm (Exact u)]
  exact ordered_three hs h₂ (Or.inl ⟨r,h,rfl⟩)

theorem mixed_three {u r : ℝ} (hu : 2 ≤ u) (hr : 2 ≤ r) :
    Exact u + Exact r + {x | Liouville x} = univ := by
  rcases le_total u r with h|h
  · exact ordered_three hu h (Or.inr rfl)
  rw [add_comm (Exact u)]
  exact ordered_three hr h (Or.inr rfl)

theorem class_nonempty {A : Set ℝ} (ha : ExponentClass A) : A.Nonempty := by
  rcases ha with ⟨r,hr,rfl⟩|rfl
  · have hz : (0:ℝ) ∈ Exact r + Exact r := by rw [(classification r hr).1]; trivial
    obtain ⟨x,hx,_⟩ := Set.mem_add.mp hz
    exact ⟨x,hx⟩
  exact dense_liouville.nonempty

theorem three_summands : ThreeSummands := by
  intro A B C ha hb hc
  have hA := class_nonempty ha
  have hB := class_nonempty hb
  have hC := class_nonempty hc
  rcases ha with ⟨u,hu,rfl⟩|rfl <;> rcases hb with ⟨r,hr,rfl⟩|rfl
  · rcases hc with ⟨s,hs,rfl⟩|rfl
    · exact finite_three hu hr hs
    · exact mixed_three hu hr
  · rcases hc with ⟨s,hs,rfl⟩|rfl
    · rw [add_right_comm]
      exact mixed_three hu hs
    · rw [add_assoc,two_infinite,Set.add_univ hA]
  · rcases hc with ⟨s,hs,rfl⟩|rfl
    · rw [add_comm _ (Exact r),add_right_comm]
      exact mixed_three hr hs
    · rw [add_comm _ (Exact r),add_assoc,two_infinite,Set.add_univ hB]
  · rw [two_infinite,Set.univ_add hC]

theorem complete_result : Agreement ∧ Matching ∧ Family ∧ Spectrum ∧ Bounds ∧
    ¬FiniteConjecture ∧ Membership ∧ Classification ∧ CommonSumset ∧ ThreeSummands :=
  ⟨agreement,matching,family,spectrum,bounds,finite_conjecture_false,membership,
   classification,common_sumset,three_summands⟩

end Sumsets
