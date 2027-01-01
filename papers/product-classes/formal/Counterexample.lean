module

public import RationalOrders
public import ScaleSpectrum

/-! The counterexample in §3. No optimisation, prime selection or converse is used. -/

public section
open Set
open scoped Pointwise ENNReal MeasureTheory
namespace Sumsets

/-- A compact subset of W₇ which is disjoint from W₂ + W₇. -/
theorem order_seven :
    ∃ F : Set ℝ, IsCompact F ∧ F ⊆ Exact 7 ∧ F ⊆ (Exact 2 + Exact 7)ᶜ ∧
      dimH F = (1 : ℝ≥0∞) / 7 ∧ μH[1/7] F = ∞ := by
  obtain ⟨C,F,_,hc,_,hm,hd,ha,he⟩ := family 7 6 (by norm_num) (by norm_num)
  rw [show D 7 6 = 1/7 by norm_num [D]] at hd hm
  have h := (ha 2 le_rfl (by norm_num)).1 7 (by norm_num)
  rw [← finite_agreement (r := 7) (by norm_num), ← finite_agreement (r := 2) le_rfl]
  refine ⟨F,hc,he (by norm_num),?_,by simpa using hd,hm⟩
  intro z hz hsum
  obtain ⟨x,hx,y,hy,hxy⟩ := Set.mem_add.mp hsum
  exact h hz (Set.mem_add.mpr ⟨x,⟨2,le_rfl,hx⟩,y,Or.inl ⟨7,le_rfl,hy⟩,hxy⟩)

/-- The finite part of Conjecture 2 fails already for (2,7). -/
theorem finite_conjecture_false : ¬FiniteConjecture := by
  intro h
  obtain ⟨F,_,_,hF,hd,_⟩ := order_seven
  have hu := dimH_mono hF
  rw [hd, h 2 7 le_rfl (by norm_num)] at hu
  norm_num at hu

end Sumsets
