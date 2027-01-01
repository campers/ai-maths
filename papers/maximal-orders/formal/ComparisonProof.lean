module

public import ComparisonQuestion
public import OrderRatio

/-! Match the printed exponents before instantiating the prime number theorem. -/

@[expose] public noncomputable section
namespace Nicolas
open MaxOrder.Main MaxOrder.Packing Real

theorem printed_cutoffs :
    Cutoffs (fun x => alpha x 0 1) (fun x => alpha x 1 2) := by
  intro x hx hX p hp hu
  exact ⟨(alpha_bounds hx hX (le_refl (0:ℝ)) zero_le_one (le_refl 1)
      (by decide) hp hu).1,
    (alpha_bounds hx hX zero_le_one (le_refl (1:ℝ)) (by decide : 1 ≤ 2)
      (le_refl 2) hp hu).1,
    printed_bounds hx hX hp hu⟩

theorem primeSum_eq (c : ℝ) (r : ℕ) :
    primeSum (fun x => alpha x c r) = nicolas c r := by
  funext x
  rw [expand, primeSum, primes, Nat.floor_one]

theorem from_prime_bound (hp : PsiBound) : Attained ∧ Ratio ∧ Sums := by
  refine ⟨fun n hn => ⟨(g_max n).1,(G_max hn).1⟩, ⟨ratio_power hp, ratio_limit hp⟩,
    (fun x => alpha x 0 1), (fun x => alpha x 1 2), printed_cutoffs, ?_⟩
  rw [primeSum_eq, primeSum_eq]
  exact ⟨asymptotic_sum hp (le_refl (0:ℝ)) zero_le_one (by decide : 1 ≤ 2),
    asymptotic_sum hp zero_le_one (le_refl (1:ℝ)) (le_refl 2),
    (relative_error hp (le_refl (0:ℝ)) zero_le_one (by decide : 1 ≤ 2)).and
      (relative_error hp zero_le_one (le_refl (1:ℝ)) (le_refl 2))⟩

end Nicolas
