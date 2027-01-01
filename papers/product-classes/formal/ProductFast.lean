module

public import SumsetCriterion
public import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber

/-! Fixed Liouville targets with a rational approximation at every large scale. -/

public section
noncomputable section
open Filter LiouvilleNumber
namespace Sumsets.MulGrid

/-- Write Q for the denominator of a factorial truncation. Its successor is
Q^(n+1). Below that successor the error bound Q^(-n) suffices. -/
private theorem factorial_scale {P Q t K : ℝ} {n : ℕ}
    (hP : 0 < P) (hQ : 1 ≤ Q) (ht : 0 < t) (hK : 0 < K)
    (hu : P^K < Q^(n+1)) (hn : (t/K+t)/(1-t/K) < n) (hk : t < K) :
    (P*Q)^t ≤ Q^n := by
  have hd := sub_pos.mpr ((div_lt_one hK).mpr hk)
  have hn' : ((n : ℝ)+1)*(t/K)+t ≤ n := by
    linarith only [(div_lt_iff₀ hd).mp hn]
  have hQ' := zero_lt_one.trans_le hQ
  have hbound := Real.rpow_le_rpow (by positivity) hu.le (div_pos ht hK).le
  rw [← Real.rpow_mul hP.le, mul_div_cancel₀ _ hK.ne',
    ← Real.rpow_natCast_mul hQ'.le, Nat.cast_add, Nat.cast_one] at hbound
  rw [Real.mul_rpow hP.le hQ'.le]
  refine (mul_le_mul_of_nonneg_right hbound (by positivity : 0 ≤ Q^t)).trans ?_
  rw [← Real.rpow_add hQ', ← Real.rpow_natCast Q n]
  exact Real.rpow_le_rpow_of_exponent_le hQ hn'

/-- The same Liouville constant in any integer base m ≥ 2 supplies all blocks
with 0 < t < K. -/
theorem factorial_blocks {m : ℕ} (hm : 2 ≤ m) {t K : ℝ} (ht : 0 < t) (hk : t < K) :
    Blocks (liouvilleNumber m) t K := by
  have hm' : 2 ≤ (m : ℝ) := by exact_mod_cast hm
  have hm₁ := one_lt_two.trans_le hm'
  have hK := ht.trans hk
  obtain ⟨N,hN⟩ := exists_nat_gt ((t/K+t)/(1-t/K))
  let Q (n : ℕ) := (m : ℝ) ^ Nat.factorial n
  have hlim : Tendsto Q atTop atTop :=
    tendsto_atTop_mono (fun n => pow_le_pow_right₀ hm₁.le n.self_le_factorial)
      (tendsto_pow_atTop_atTop_of_one_lt hm₁)
  filter_upwards [(tendsto_rpow_atTop hK).eventually (eventually_ge_atTop (Q N)),
    eventually_gt_atTop 0] with P hP hP'
  obtain ⟨n,hn,hl,hu⟩ := hlim.exists_le_lt_succ hP
  have hsucc : Q (n+1) = Q n ^ (n+1) := by
    unfold Q
    rw [Nat.factorial_succ, mul_comm, pow_mul]
  rw [hsucc] at hu
  have hscale := factorial_scale hP' (one_le_pow₀ hm₁.le) ht hK hu
    (hN.trans_le (Nat.cast_le.mpr hn)) hk
  obtain ⟨p,hp⟩ := partialSum_eq_rat (zero_lt_two.trans_le hm) n
  let q := Rat.divInt p (m ^ Nat.factorial n : ℕ)
  have hq : (q : ℝ) = partialSum m n := by
    rw [hp]
    simp only [q, Rat.cast_divInt, Int.cast_natCast]
  have hd : q.den ≤ m ^ Nat.factorial n :=
    Nat.le_of_dvd (pow_pos (zero_lt_two.trans_le hm) _)
      (Int.natCast_dvd_natCast.mp (Rat.den_dvd p (m ^ Nat.factorial n : ℕ)))
  have hd' : (q.den : ℝ) ≤ Q n := by
    unfold Q
    exact_mod_cast hd
  refine ⟨q, hd'.trans hl, ?_⟩
  rw [hq, ← partialSum_add_remainder hm₁ n, add_sub_cancel_left,
    abs_of_pos (remainder_pos hm₁ n)]
  have hden : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
  refine (remainder_lt n hm').le.trans (one_div_le_one_div_of_le (by positivity) ?_)
  exact (Real.rpow_le_rpow (by positivity)
    (mul_le_mul_of_nonneg_left hd' hP'.le) ht.le).trans hscale

theorem common_fast_blocks :
    ∃ z : ℝ, Liouville z ∧ ∀ t K : ℝ, 0 < t → t < K → Blocks z t K :=
  ⟨liouvilleNumber (2 : ℕ), liouville_liouvilleNumber (m := 2) le_rfl,
    fun _ _ ht hk => factorial_blocks (m := 2) le_rfl ht hk⟩

theorem fast_blocks {t K : ℝ} (ht : 2 < t) (hk : t < K) :
    ∃ z : ℝ, Liouville z ∧ Blocks z t K := by
  obtain ⟨z,hz,h⟩ := common_fast_blocks
  exact ⟨z,hz,h t K (zero_lt_two.trans ht) hk⟩

end Sumsets.MulGrid
