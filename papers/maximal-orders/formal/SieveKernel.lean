module

public import SieveCount
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section
namespace MaxOrder.Sieve
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open scoped Real

/-- Phase in turns. -/
def wave (x : ℝ) : ℂ := Complex.exp (↑(2 * π * x) * Complex.I)

/-- The Fourier sum on an individual set of multiples. -/
def harmonicSum (A : Finset ℕ) (θ : ℕ → ℝ) (d h : ℕ) : ℂ :=
  ∑ n ∈ A, if d ∣ n then wave (h * θ n) else 0

theorem norm_wave (x : ℝ) : ‖wave x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem wave_add (x y : ℝ) : wave (x + y) = wave x * wave y := by
  simp only [wave, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem re_wave (x : ℝ) : (wave x).re = Real.cos (2 * π * x) :=
  Complex.exp_ofReal_mul_I_re _

theorem translate_bound (A : Finset ℕ) (θ : ℕ → ℝ) (d h : ℕ) (v : ℝ) :
    |mass A (fun n => Real.cos (2 * π * (h * (θ n - v)))) d| ≤
      ‖harmonicSum A θ d h‖ := by
  have hu : mass A (fun n => Real.cos (2 * π * (h * (θ n - v)))) d =
      (harmonicSum A θ d h * wave (-(h * v))).re := by
    unfold mass harmonicSum
    rw [sum_mul, Complex.re_sum]
    apply sum_congr rfl
    intro n _
    by_cases hn : d ∣ n
    · rw [ite_eq_left hn, ite_eq_left hn, ← wave_add, re_wave]
      dsimp
      rw [mul_sub, sub_eq_add_neg]
    · simp [hn]
  rw [hu]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, norm_wave, mul_one]

/-- Real form of the squared geometric sum. -/
def kernel (J : ℕ) (x : ℝ) :=
  (∑ j ∈ range J, Real.cos (2 * π * (j * x)))^2 +
  (∑ j ∈ range J, Real.sin (2 * π * (j * x)))^2

theorem kernel_nonneg (J : ℕ) (x : ℝ) : 0 ≤ kernel J x :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem kernel_expand (J : ℕ) (x : ℝ) :
    kernel J x = ∑ j ∈ range J, ∑ k ∈ range J, Real.cos (2 * π * (((j : ℝ) - k) * x)) := by
  simp only [kernel, sq, sum_mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  rw [sub_mul, mul_sub, Real.cos_sub]

theorem cosine_lower {x : ℝ} {J j : ℕ} (hj : j ∈ range J)
    (hx : ∃ m : ℤ, |x - m| ≤ 1 / (6 * (J : ℝ))) :
    (1 : ℝ) / 2 ≤ Real.cos (2 * π * (j * x)) := by
  obtain ⟨m, hm⟩ := hx
  have hj' : (j : ℝ) < J := by exact_mod_cast mem_range.mp hj
  have hJ : (0 : ℝ) < J := lt_of_le_of_lt (Nat.cast_nonneg _) hj'
  have ht : |2 * π * (j * (x - m))| ≤ π / 3 := by
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * π), abs_mul, Nat.abs_cast]
    calc
      _ ≤ 2 * π * (J * (1 / (6 * (J : ℝ)))) := by gcongr
      _ = _ := by field_simp; ring
  have he : 2 * π * (j * x) = 2 * π * (j * (x - m)) + ((j * m : ℤ) : ℝ) * (2 * π) := by
    push_cast
    ring
  rw [he, Real.cos_add_int_mul_two_pi, ← Real.cos_abs, ← Real.cos_pi_div_three]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) ht

theorem kernel_lower {x : ℝ} {J : ℕ}
    (hx : ∃ m : ℤ, |x - m| ≤ 1 / (6 * (J : ℝ))) :
    ((J : ℝ) / 2)^2 ≤ kernel J x := by
  have h : (J : ℝ) / 2 ≤ ∑ j ∈ range J, Real.cos (2 * π * (j * x)) := by
    calc
      _ = ∑ _j ∈ range J, (1:ℝ) / 2 := by rw [sum_const, nsmul_eq_mul, card_range]; ring
      _ ≤ _ := sum_le_sum fun _ hj => cosine_lower hj hx
  exact (pow_le_pow_left₀ (by positivity) h 2).trans (le_add_of_nonneg_right (sq_nonneg _))

/-- Normalize the kernel so a hit on the arc contributes at least one. -/
def major (J : ℕ) (θ : ℕ → ℝ) (v : ℝ) (n : ℕ) :=
  4 / (J : ℝ)^2 * kernel J (θ n - v)

theorem major_lower {J n : ℕ} {θ : ℕ → ℝ} {v : ℝ} (hJ : 0 < J)
    (hx : ∃ m : ℤ, |θ n - v - m| ≤ 1 / (6 * (J : ℝ))) : 1 ≤ major J θ v n := by
  have h := kernel_lower hx
  have hp : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  unfold major
  field_simp
  linarith

def pair (θ : ℕ → ℝ) (v : ℝ) (j k n : ℕ) :=
  Real.cos (2 * π * (((j : ℝ) - k) * (θ n - v)))

theorem pair_swap (θ : ℕ → ℝ) (v : ℝ) (j k : ℕ) :
    pair θ v j k = pair θ v k j := by
  funext n
  unfold pair
  rw [← neg_sub (k : ℝ) j, neg_mul, mul_neg, Real.cos_neg]

theorem pair_below {A : Finset ℕ} {θ : ℕ → ℝ} {d J j k : ℕ} {E : ℝ} (v : ℝ)
    (hjk : k < j) (hj : j ∈ range J)
    (hf : ∀ h : ℕ, 0 < h → h < J → ‖harmonicSum A θ d h‖ ≤ E / d) :
    |mass A (pair θ v j k) d| ≤ E / d := by
  have hd := hf (j-k) (Nat.sub_pos_of_lt hjk)
    ((Nat.sub_le _ _).trans_lt (mem_range.mp hj))
  have h := (translate_bound A θ d (j-k) v).trans hd
  unfold pair
  simpa only [Nat.cast_sub hjk.le] using h

theorem pair_error {A : Finset ℕ} {θ : ℕ → ℝ} {d J j k : ℕ} {X E : ℝ} (v : ℝ)
    (hj : j ∈ range J) (hk : k ∈ range J)
    (h0 : |mass A (fun _ => 1) d - X / d| ≤ E / d)
    (hf : ∀ h : ℕ, 0 < h → h < J → ‖harmonicSum A θ d h‖ ≤ E / d) :
    |mass A (pair θ v j k) d - (if k = j then X / d else 0)| ≤ E / d := by
  rcases lt_trichotomy k j with h | rfl | h
  · rw [ite_eq_right h.ne, sub_zero]
    exact pair_below _ h hj hf
  · unfold pair
    simpa only [sub_self, zero_mul, mul_zero, Real.cos_zero, ↓reduceIte] using h0
  · rw [ite_eq_right h.ne', sub_zero, pair_swap]
    exact pair_below _ h hk hf

theorem kernel_mass (A : Finset ℕ) (θ : ℕ → ℝ) (v : ℝ) (d J : ℕ) :
    mass A (fun n => kernel J (θ n - v)) d =
    ∑ j ∈ range J, ∑ k ∈ range J, mass A (pair θ v j k) d := by
  unfold mass
  simp only [kernel_expand, ← sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro _ _
  rw [sum_comm]
  rfl

theorem kernel_error {A : Finset ℕ} {θ : ℕ → ℝ} {d J : ℕ} {X E : ℝ} (v : ℝ)
    (h0 : |mass A (fun _ => 1) d - X / d| ≤ E / d)
    (hf : ∀ h : ℕ, 0 < h → h < J → ‖harmonicSum A θ d h‖ ≤ E / d) :
    |mass A (fun n => kernel J (θ n - v)) d - J * (X / d)| ≤
    (J : ℝ)^2 * (E / d) := by
  have hdiag : (J : ℝ) * (X / d) =
      ∑ j ∈ range J, ∑ k ∈ range J, if k = j then X / d else 0 := by
    rw [← nsmul_eq_mul, ← card_range J, ← sum_const]
    rw [card_range]
    apply sum_congr rfl
    intro j hj
    rw [sum_ite_eq', ite_eq_left hj]
  rw [kernel_mass, hdiag]
  simp only [← sum_sub_distrib]
  calc
    _ ≤ ∑ _j ∈ range J, ∑ _k ∈ range J, E / d := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
      intro j hj
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
      intro k hk
      exact pair_error _ hj hk h0 hf
    _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul]; ring

theorem major_error {A : Finset ℕ} {θ : ℕ → ℝ} {d J : ℕ} {X E : ℝ}
    (v : ℝ) (hJ : 0 < J)
    (h0 : |mass A (fun _ => 1) d - X / d| ≤ E / d)
    (hf : ∀ h : ℕ, 0 < h → h < J → ‖harmonicSum A θ d h‖ ≤ E / d) :
    |mass A (major J θ v) d - (4 * X / J) / d| ≤ 4 * E / d := by
  have hm : mass A (major J θ v) d =
      4 / (J : ℝ)^2 * mass A (fun n => kernel J (θ n - v)) d := by
    simp only [major, mass, mul_sum, mul_ite, mul_zero]
  have hj : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  rw [hm, show 4 * X / J / d = 4 / (J : ℝ)^2 * (J * (X / d)) by
        rw [div_eq_mul_inv (4 * X / _), div_eq_mul_inv X]
        field_simp,
      ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 / (J : ℝ)^2)]
  refine (mul_le_mul_of_nonneg_left (kernel_error v h0 hf) (by positivity)).trans ?_
  rw [← mul_assoc, div_mul_cancel₀ _ (by positivity)]
  exact le_of_eq (by ring)

/-- Short arc count from exponential sums on multiples. X estimates the length of
the integer interval, with E/d allowed as error in every frequency including zero. -/
theorem short_arc {A S : Finset ℕ} {θ : ℕ → ℝ} {T J : ℕ} {X E : ℝ}
    (v : ℝ) (hT : 1 ≤ T) (hJ : 0 < J) (hx : 0 ≤ X) (he : 0 ≤ E)
    (hs : ∀ p ∈ S, p ∈ A ∧ p.Prime ∧ T < p ∧
      ∃ m : ℤ, |θ p - v - m| ≤ 1 / (6 * (J : ℝ)))
    (h0 : ∀ d ∈ Icc 1 (T^2), |mass A (fun _ => 1) d - X / d| ≤ E / d)
    (hf : ∀ d ∈ Icc 1 (T^2), ∀ h : ℕ, 0 < h → h < J → ‖harmonicSum A θ d h‖ ≤ E / d) :
    (S.card : ℝ) ≤ 16 * (X / (J * H T) + E * (H T)^3) := by
  have sub : S ⊆ counted A T (major J θ v) := by
    intro p hp
    obtain ⟨ha, hp', ht, hm⟩ := hs p hp
    exact mem_filter.mpr ⟨ha, hp', ht, major_lower hJ hm⟩
  have hn (n : ℕ) (_ : n ∈ A) : 0 ≤ major J θ v n :=
    mul_nonneg (by positivity) (kernel_nonneg _ _)
  refine (Nat.cast_le.mpr (card_le_card sub)).trans ?_
  refine (sieve_count (X := 4 * X / J) (E := 4 * E) hT hn
    (by positivity) (by positivity) (fun d hd => major_error v hJ (h0 d hd) (hf d hd))).trans ?_
  exact le_of_eq (by simp only [div_eq_mul_inv, mul_inv]; ring)

end MaxOrder.Sieve
