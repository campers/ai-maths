module

public import SignalSquare
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section
namespace MaxOrder.Osc
open Finset Real

/-- Concatenation in the real start variable. -/
theorem join_signal (f : ℝ → ℝ) (a : ℝ) (m n : ℕ) :
    signal f a (m+n) = signal f a m + signal f (a+m) n := by
  unfold signal
  rw [sum_range_add]
  simp only [Nat.cast_add, add_assoc]

theorem trim_signal (f : ℝ → ℝ) (a : ℝ) {n H i : ℕ} (hi : i ≤ H) (hn : H ≤ n) :
    ‖signal f a n - signal f (a+i) (n-H)‖ ≤ H := by
  have h : signal f a n =
      signal f a i + signal f (a+i) (n-H) + signal f (a+i+↑(n-H : ℕ)) (H-i) := by
    calc
      _ = signal f a (i+(n-H)+(H-i)) := by congr 1; omega
      _ = _ := by rw [join_signal, join_signal, Nat.cast_add, add_assoc a]
  rw [h, show ∀ x y z : ℂ, x+y+z-y=x+z by intros; ring]
  exact (norm_add_le ..).trans ((add_le_add (norm_signal _ _ _) (norm_signal _ _ _)).trans
    (by rw [Nat.cast_sub hi]; linarith))

/-- Deduce a bound for the untrimmed sum from its equally spaced translates. -/
theorem trim_average {f : ℝ → ℝ} {a R : ℝ} {Q r n : ℕ} (hQ : 0 < Q) (hn : Q*r ≤ n)
    (h : ‖∑ i ∈ range Q, signal f (a + ↑(i*r:ℕ)) (n-Q*r)‖ ≤ Q * R) :
    ‖signal f a n‖ ≤ ↑(Q*r:ℕ) + R := by
  have herr :
      ‖∑ i ∈ range Q, (signal f a n - signal f (a + ↑(i*r:ℕ)) (n-Q*r))‖ ≤
        (Q:ℝ) * ↑(Q*r:ℕ) := by
    calc
      _ ≤ ∑ _i ∈ range Q, (↑(Q*r:ℕ):ℝ) := by
        apply norm_sum_le_of_le
        intro i hi
        exact trim_signal f a (Nat.mul_le_mul_right r (mem_range.mp hi).le) hn
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at herr
  let s := ∑ i ∈ range Q, signal f (a + ↑(i*r:ℕ)) (n-Q*r)
  have ht := (norm_le_norm_sub_add ((Q:ℂ) * signal f a n) s).trans (add_le_add herr h)
  rw [norm_mul, Complex.norm_natCast, ← mul_add] at ht
  exact (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hQ)).mp ht

/-- One differencing step with Q shifts separated by r. Trimming the same number
of places at each shift leaves all correlations on intervals of equal length. -/
theorem sparse_step {f : ℝ → ℝ} {a B M R : ℝ} {Q r n : ℕ}
    (hQ : 0 < Q) (hn : (n:ℝ) ≤ 2*M) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hscale : 4*M^2 + 2*M*Q*B ≤ Q*R^2)
    (hc : ∀ i ∈ range Q, ∀ j < i,
      ‖signal (delta ((i:ℝ)*r-j*r) f) (a+↑(j*r:ℕ)) (n-Q*r)‖ ≤ B) :
    ‖signal f a n‖ ≤ ↑(Q*r:ℕ) + R := by
  by_cases ht : Q*r ≤ n
  · apply trim_average hQ ht
    apply le_of_sq_le_sq _ (by positivity)
    have hcorr : ∀ i ∈ range Q, ∀ j < i, corr (translates f a r) (n-Q*r) i j ≤ B := by
      intro i hi j hj
      rw [corr_translates]
      exact (Complex.re_le_norm _).trans (hc i hi j hj)
    have hv := corr_total hB (z := translates f a r) (fun _ _ => norm_unit _) hcorr
    have hu : (↑(n-Q*r:ℕ) : ℝ) ≤ 2*M := (Nat.cast_le.mpr (Nat.sub_le _ _)).trans hn
    have hM : 0 ≤ M := by linarith [Nat.cast_nonneg (α := ℝ) n]
    refine hv.trans ?_
    calc
      _ ≤ 2*M * ((Q:ℝ)*(2*M + Q*B)) := by gcongr
      _ ≤ (Q*R)^2 := by
        linear_combination (Q:ℝ) * hscale
  · exact (norm_signal _ _ _).trans ((Nat.cast_le.mpr (le_of_not_ge ht)).trans
        (le_add_of_nonneg_right hR))

end MaxOrder.Osc
