module

public import ComparisonProof
import TauCeti.NumberTheory.Chebyshev.DeLaValleePoussin

@[expose] public noncomputable section
namespace MaxOrder.Main
open Real Filter Asymptotics

theorem prime_input : PsiBound :=
  Chebyshev.exists_abs_psi_sub_le_mul_exp_neg_mul_sqrt_log_one_le

/-- The two equivalences conjectured just after Lemma 10 in Nicolas (2000), p. 194. -/
theorem nicolas_sums :
    U ~[atTop] (fun x => x/log x * log (log x)) ∧
    V ~[atTop] (fun x => x/log x * log (log x)) := by
  exact ⟨asymptotic_sum prime_input (le_refl (0:ℝ)) zero_le_one (by decide : 1 ≤ 2),
    asymptotic_sum prime_input zero_le_one (le_refl (1:ℝ)) (le_refl 2)⟩

theorem nicolas_rate :
    ∀ᶠ x : ℝ in atTop,
      |U x / target x - 1| ≤ 1300 / log (log (log x)) ∧
      |V x / target x - 1| ≤ 1300 / log (log (log x)) :=
  (relative_error prime_input (le_refl (0:ℝ)) zero_le_one (by decide : 1 ≤ 2)).and
    (relative_error prime_input zero_le_one (le_refl (1:ℝ)) (le_refl 2))

open Packing
open scoped Topology

/-- Logarithmic form of the maximal-order conjecture after Nicolas's Theorem 2. -/
theorem nicolas_ratio :
    Tendsto (fun n : ℕ => log ((G n : ℝ) / g n) / log (log n)) atTop (𝓝 1) :=
  ratio_limit prime_input

/-- Power form, with an eventual bound on the exponent error. -/
theorem nicolas_orders :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ n : ℕ in atTop, (G n : ℝ) / g n = (log n) ^ (1 + e n) ∧
      |e n| ≤ 3000 / log (log (log n)) :=
  ratio_power prime_input

end MaxOrder.Main

/-- Theorems 1–2 in the terminology of the standalone question files. -/
theorem Nicolas.answer_comparison : Nicolas.Attained ∧ Nicolas.Ratio ∧ Nicolas.Sums :=
  Nicolas.from_prime_bound MaxOrder.Main.prime_input
