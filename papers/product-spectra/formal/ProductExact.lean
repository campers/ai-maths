module

public import ProductLocal

/-! The product criterion and the multiplicity theorem do not use the addition criterion. -/

public section
noncomputable section
open Set Filter
open scoped Topology
namespace Sumsets.MulGrid
open Sumsets.Sieve

open scoped Pointwise
variable {r s z : ℝ} {A B : Set ℝ}

theorem finite_class (hr : 2 ≤ r) : ExponentClass (Exact r) := Or.inl ⟨r,hr,rfl⟩

theorem liouville_class : ExponentClass {x | Liouville x} := Or.inr rfl

private theorem criterion_core (hr : 2 ≤ r) (hb : ExponentClass B)
    (h : B ⊆ A) (hi : ∀ x ∈ A, Irrational x) {E : Set ℝ}
    (he : E ⊆ (Low r * A)ᶜ)
    (hd : ∀ z : ℝ, z ≠ 0 → z ∉ E → Dilation z (Exact r) B) :
    (Exact r * B)ᶜ = {0} ∪ E ∧ Exact r * B = Low r * A := by
  have h₁ : (Exact r * B)ᶜ ⊆ {0} ∪ E := by
    intro z hz
    by_cases h₀ : z = 0
    · exact Or.inl h₀
    exact Or.inr (Classical.byContradiction fun hn => hz ((hd z h₀ hn).mem hb))
  have h₂ : {0} ∪ E ⊆ (Low r * A)ᶜ := by
    rintro z (hz|hz)
    · change z = 0 at hz
      intro hm
      obtain ⟨x,⟨_,_,hx⟩,y,hy,hxy⟩ := Set.mem_mul.mp hm
      exact (mul_ne_zero hx.1.ne_zero (hi y hy).ne_zero) (hxy.trans hz)
    exact he hz
  have h₃ : Exact r * B ⊆ Low r * A := by
    intro z hz
    obtain ⟨x,hx,y,hy,he⟩ := Set.mem_mul.mp hz
    rw [← finite_agreement hr] at hx
    exact Set.mem_mul.mpr ⟨x,⟨r,le_rfl,hx⟩,y,h hy,he⟩
  exact ⟨Subset.antisymm h₁ (h₂.trans (compl_subset_compl.mpr h₃)),
    Subset.antisymm h₃ (compl_subset_compl.mp (h₁.trans h₂))⟩

theorem product_criterion : ProductCriterion := by
  intro r hr
  constructor
  · intro s hs
    apply criterion_core hr (finite_class (hr.trans hs)) _ _ (blocks_mixed hr)
      (fun _ h₀ h => finite_dilation hr hs h₀ h)
    · intro x hx
      rw [← finite_agreement (hr.trans hs)] at hx
      exact Or.inl ⟨s,le_rfl,hx⟩
    · rintro x (⟨_,_,hx⟩|hx)
      · exact hx.1
      exact hx.irrational
  exact criterion_core hr liouville_class Subset.rfl (fun _ hx => Liouville.irrational hx)
    (blocks_mixed_inf hr) (fun _ h₀ h => infinite_dilation hr h₀ h)

theorem two_liouville : {x : ℝ | Liouville x} * {x | Liouville x} = {x | x ≠ 0} := by
  exact Subset.antisymm (fun _ h => class_prod_ne liouville_class liouville_class h)
    (fun _ h => (both_dilation h).mem liouville_class)

theorem dilation_of_product (ha : ExponentClass A) (hb : ExponentClass B)
    (hp : z ∈ A * B) : Dilation z A B := by
  have hz := class_prod_ne ha hb hp
  have hf {a b : ℝ} (h₁ : 2 ≤ a) (h₂ : a ≤ b) (h : z ∈ Exact a * Exact b) :
      Dilation z (Exact a) (Exact b) := by
    apply finite_dilation h₁ h₂ hz
    intro ho
    exact (((product_criterion a h₁).1 b h₂).1.symm.subset (Or.inr ho)) h
  have hi {a : ℝ} (h₁ : 2 ≤ a) (h : z ∈ Exact a * {x | Liouville x}) :
      Dilation z (Exact a) {x | Liouville x} := by
    apply infinite_dilation h₁ hz
    intro ho
    exact ((product_criterion a h₁).2.1.symm.subset (Or.inr ho)) h
  rcases ha with ⟨r,hr,rfl⟩|rfl <;> rcases hb with ⟨s,hs,rfl⟩|rfl
  · rcases le_total r s with h|h
    · exact hf hr h hp
    rw [mul_comm] at hp
    exact (hf hs h hp).swap hz (finite_class hs) (finite_class hr)
  · exact hi hr hp
  · rw [mul_comm] at hp
    exact (hi hs hp).swap hz (finite_class hs) liouville_class
  exact both_dilation hz

theorem local_products : LocalProducts := by
  intro A B ha hb z hp
  exact (dilation_of_product ha hb hp).many (class_prod_ne ha hb hp) hb

end Sumsets.MulGrid
