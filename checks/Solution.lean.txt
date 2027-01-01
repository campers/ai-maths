module

public import RationalOrders
public import ScaleSpectrum

open Sumsets
open Set
open scoped Pointwise ENNReal MeasureTheory

/-- A single compact set of Hausdorff dimension 1/7 misses the sumsets
for the exponent pairs (2,s) for every finite real s ≥ 7, including 7 and 30.
Here W r consists of the reals whose exact irrationality exponent is r.
The supremum is specified by IsLUB and the rationals use reduced denominators. -/
public theorem ExactSums.common_obstruction :
    let W := fun r : ℝ => {x : ℝ | IsLUB
      {u : ℝ | {q : ℚ | |x - (q : ℝ)| ≤ 1 / (q.den : ℝ) ^ u}.Infinite} r}
    ∃ F : Set ℝ, IsCompact F ∧ F ⊆ W 7 ∧ dimH F = (1 : ℝ≥0∞) / 7 ∧
      ∀ s : ℝ, 7 ≤ s → F ⊆ (W 2 + W s)ᶜ ∧
        (1 : ℝ≥0∞) / 7 ≤ dimH ((W 2 + W s)ᶜ) :=
  by
    change ∃ F : Set ℝ, IsCompact F ∧ F ⊆ Exact 7 ∧ dimH F = (1 : ℝ≥0∞) / 7 ∧
      ∀ s : ℝ, 7 ≤ s → F ⊆ (Exact 2 + Exact s)ᶜ ∧
        (1 : ℝ≥0∞) / 7 ≤ dimH ((Exact 2 + Exact s)ᶜ)
    obtain ⟨C,F,_,hc,_,_,hd,ha,he⟩ := family 7 6 (by norm_num) (by norm_num)
    rw [show D 7 6 = 1/7 by norm_num [D]] at hd
    have dim : dimH F = (1 : ℝ≥0∞) / 7 := by simpa using hd
    refine ⟨F,hc,?_,dim,?_⟩
    · rw [← finite_agreement (r := 7) (by norm_num)]
      exact he (by norm_num)
    intro s hs
    have h := (ha 2 le_rfl (by norm_num)).1 7 (by norm_num)
    have sub : F ⊆ (Exact 2 + Exact s)ᶜ := by
      rw [← finite_agreement (r := s) (by linarith), ← finite_agreement (r := 2) le_rfl]
      intro z hz hsum
      obtain ⟨x,hx,y,hy,hxy⟩ := Set.mem_add.mp hsum
      exact h hz (Set.mem_add.mpr ⟨x,⟨2,le_rfl,hx⟩,y,Or.inl ⟨s,hs,hy⟩,hxy⟩)
    exact ⟨sub, dim ▸ dimH_mono sub⟩
