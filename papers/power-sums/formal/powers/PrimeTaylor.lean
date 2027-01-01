module

public import FourCoprime

@[expose] public section

noncomputable section
namespace PowerSum
open MvPolynomial
local notation "R" => MvPolynomial (Fin 4) ℂ

/-- The quadratic remainder at the diagonal, with the exponent indexed from two. -/
private theorem phase_remainder (m : ℕ) (x y : R) (w : Fin 4 → ℂ)
    (h : eval w x = eval w y) :
    ∃ B : R, 2 * (x ^ (m + 2) - y ^ (m + 2)) -
      (m + 2 : ℕ) * y ^ m * (x ^ 2 - y ^ 2) = (x - y) ^ 2 * B ∧
      eval w B = (m + 2 : ℕ) * (m : ℂ) * (eval w y) ^ m := by
  induction m with
  | zero =>
    refine ⟨0, ?_, ?_⟩
    · norm_num
    · simp
  | succ m ih =>
    obtain ⟨B, hB, he⟩ := ih
    refine ⟨x * B + y ^ m * ((m + 2 : ℕ) * (x + y) - y), ?_, ?_⟩
    · calc
        _ = x * (2 * (x ^ (m + 2) - y ^ (m + 2)) -
            (m + 2 : ℕ) * y ^ m * (x ^ 2 - y ^ 2)) +
            (x - y) ^ 2 * (y ^ m * ((m + 2 : ℕ) * (x + y) - y)) := by
              push_cast
              ring
        _ = _ := by rw [hB]; ring
    · simp only [map_add, map_mul, map_pow, map_sub, map_natCast, h, he]
      push_cast
      ring

theorem phase_taylor (n : ℕ) (hn : 2 < n) (i : Fin 4) (z : ℂ)
    (hz : z ^ (n - 2) = 1) (w : Fin 4 → ℂ) (h0 : w 0 = 1) (hi : w i = z) :
    ∃ B : R, (2 : R) * (X i ^ n - (C z * X 0) ^ n) -
      (n : R) * X 0 ^ (n - 2) * (X i ^ 2 - (C z * X 0) ^ 2) =
      (X i - C z * X 0) ^ 2 * B ∧ eval w B = (n : ℂ) * ((n : ℂ) - 2) := by
  obtain ⟨B, hB, he⟩ := phase_remainder (n - 2) (X i) (C z * X 0) w (by simp [h0, hi])
  rw [Nat.sub_add_cancel hn.le, mul_pow (C z) (X 0) (n - 2), ← map_pow, hz, map_one, one_mul] at hB
  refine ⟨B, hB, ?_⟩
  rw [he, Nat.sub_add_cancel hn.le, map_mul, eval_C, eval_X, h0, mul_one, hz, mul_one,
    Nat.cast_sub hn.le, Nat.cast_ofNat]

end PowerSum
