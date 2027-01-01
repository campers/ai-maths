module

public import ProductAgreement

/-! Three exact classes suffice for every nonzero target. -/

public section
noncomputable section
open Set Filter
open scoped Topology
namespace Sumsets.MulGrid
open scoped Pointwise

variable {A B C : Set ℝ} {r s u : ℝ}

/-- The lowest finite class can itself be represented using the other two. -/
theorem ordered_three (hu : 2 ≤ u) (hb : AtLeast u B) (hc : AtLeast u C) :
    Exact u * B * C = {z | z ≠ 0} := by
  have hclass {S : Set ℝ} (h : AtLeast u S) : ExponentClass S := by
    rcases h with ⟨s,hs,rfl⟩|rfl
    · exact finite_class (hu.trans hs)
    exact liouville_class
  rw [mul_assoc]
  apply Subset.antisymm
  · intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_mul.mp hz
    exact mul_ne_zero (class_irrational (finite_class hu) hx).ne_zero
      (class_prod_ne (hclass hb) (hclass hc) hy)
  intro z hz
  have h : z ∈ Exact u * Exact u := by rwa [(product_classification u hu).1]
  obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_mul.mp h
  exact Set.mem_mul.mpr ⟨x,hx,y,contains_lower hu hb hc hu le_rfl hy,rfl⟩

theorem finite_three (hu : 2 ≤ u) (hr : 2 ≤ r) (hs : 2 ≤ s) :
    Exact u * Exact r * Exact s = {z | z ≠ 0} := by
  rcases le_total u r with h|h
  · rcases le_total u s with h'|h'
    · exact ordered_three hu (Or.inl ⟨r,h,rfl⟩) (Or.inl ⟨s,h',rfl⟩)
    rw [mul_comm,← mul_assoc]
    exact ordered_three hs (Or.inl ⟨u,h',rfl⟩) (Or.inl ⟨r,h'.trans h,rfl⟩)
  rw [mul_comm (Exact u)]
  rcases le_total r s with h'|h'
  · exact ordered_three hr (Or.inl ⟨u,h,rfl⟩) (Or.inl ⟨s,h',rfl⟩)
  rw [mul_comm,← mul_assoc]
  exact ordered_three hs (Or.inl ⟨r,h',rfl⟩) (Or.inl ⟨u,h'.trans h,rfl⟩)

theorem mixed_three (hu : 2 ≤ u) (hr : 2 ≤ r) :
    Exact u * Exact r * {x | Liouville x} = {z | z ≠ 0} := by
  rcases le_total u r with h|h
  · exact ordered_three hu (Or.inl ⟨r,h,rfl⟩) (Or.inr rfl)
  rw [mul_comm (Exact u)]
  exact ordered_three hr (Or.inl ⟨u,h,rfl⟩) (Or.inr rfl)

theorem three_factors : ThreeFactors := by
  intro A B C ha hb hc
  rcases ha with ⟨u,hu,rfl⟩|rfl <;> rcases hb with ⟨r,hr,rfl⟩|rfl
  · rcases hc with ⟨s,hs,rfl⟩|rfl
    · exact finite_three hu hr hs
    · exact mixed_three hu hr
  · rcases hc with ⟨s,hs,rfl⟩|rfl
    · rw [mul_right_comm]
      exact mixed_three hu hs
    exact ordered_three hu (Or.inr rfl) (Or.inr rfl)
  · rw [mul_comm _ (Exact r)]
    rcases hc with ⟨s,hs,rfl⟩|rfl
    · rw [mul_right_comm]
      exact mixed_three hr hs
    exact ordered_three hr (Or.inr rfl) (Or.inr rfl)
  rcases hc with ⟨s,hs,rfl⟩|rfl
  · rw [mul_comm,← mul_assoc]
    exact ordered_three hs (Or.inr rfl) (Or.inr rfl)
  rw [two_liouville]
  ext z
  constructor
  · intro hz
    obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_mul.mp hz
    exact mul_ne_zero hx (Liouville.irrational hy).ne_zero
  intro hz
  obtain ⟨x,hx⟩ := class_nonempty liouville_class
  have hh := (Liouville.irrational hx).ne_zero
  exact Set.mem_mul.mpr ⟨z/x,div_ne_zero hz hh,x,hx,div_mul_cancel₀ _ hh⟩

end Sumsets.MulGrid

namespace Sumsets
open MulGrid

theorem product_result :
    Agreement ∧ ProductCriterion ∧ ProductAgreement ∧ ProblemFive ∧ ProductClassification ∧
    SharpFamily ∧ LocalProducts ∧ CommonProducts ∧ ThreeFactors :=
  ⟨agreement, product_criterion, product_agreement, problem_five, product_classification,
    sharp_family, local_products, common_products, three_factors⟩

end Sumsets
