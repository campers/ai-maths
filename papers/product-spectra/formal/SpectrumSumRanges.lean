module

public import SpectrumFailureRange
public import SpectrumGeneric

/-! The geometric sum costs a factor of at most two, uniformly in the last index. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Distribution

@[expose] def PerIndex : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ m : ℕ, 1 ≤ m →
    ((failedAt m).card:ℝ) ≤ A*ratio^m*(m+1:ℝ)^4

theorem per_index (H : Hilbert) (Z : ∀ d, boundedGRH d) : PerIndex := by
  obtain ⟨C,hC,h⟩ := H
  let A : ℝ := ((failedAt 1).card:ℝ)+2*C*8000000
  have ha : 0 < A := by unfold A; positivity
  refine ⟨A,ha,?_⟩
  intro m hm
  by_cases hl : 2 ≤ m
  · have h₀ (i : Bool) : ((failures (family i m) (cutoff m)).card:ℝ) ≤
        C*(8000000*ratio^m*(m+1:ℝ)^4) := by
      obtain ⟨hd,hi⟩ := generic_irred i m hl
      exact (h _ hd hi (Z _) _ (cutoff_pos m)).trans
        (mul_le_mul_of_nonneg_left (price_bound i hm) hC.le)
    rw [failedAt,ite_eq_right (not_lt.mpr hl)]
    refine (Nat.cast_le.mpr (Finset.card_union_le _ _)).trans ?_
    rw [Nat.cast_add]
    refine (add_le_add (h₀ false) (h₀ true)).trans ?_
    have hr := ratio_pos
    calc
      _ = (2*C*8000000)*ratio^m*(m+1:ℝ)^4 := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)
  have he : m = 1 := by omega
  subst m
  have h₁ : ((failedAt 1).card:ℝ) ≤ A := le_add_of_nonneg_right (by positivity)
  refine h₁.trans ?_
  rw [pow_one]
  exact (le_mul_of_one_le_right ha.le (le_trans (by norm_num) ratio_ge)).trans
    (le_mul_of_one_le_right (mul_pos ha ratio_pos).le (by norm_num))

theorem sum_ranges (h : PerIndex) :
    ∃ A : ℝ, 0 < A ∧ ∀ k : ℕ, ((through k).card:ℝ) ≤ A*ratio^k*(k+1:ℝ)^4 := by
  obtain ⟨A,ha,hm⟩ := h
  have hr := ratio_pos
  refine ⟨2*A,by positivity,?_⟩
  intro k
  induction k with
  | zero => simp [through]; positivity
  | succ k ih =>
    rw [through]
    refine (Nat.cast_le.mpr (Finset.card_union_le _ _)).trans ?_
    rw [Nat.cast_add]
    have hp : ((through k).card:ℝ) ≤ A*ratio^(k+1)*((↑(k+1):ℝ)+1)^4 := by
      refine ih.trans ?_
      rw [pow_succ ratio,show 2*A*ratio^k=A*(ratio^k*2) by ring]
      gcongr
      · exact ratio_ge
      norm_num
    refine (add_le_add hp (hm _ (by omega))).trans ?_
    exact le_of_eq (by ring)

end Sumsets.Spectra.IntegerFamily.Distribution
