module

public import SpectrumDecision
public import SpectrumCertificate

/-! The denominator floor y > 1 gives a rational bound on the number of steps. -/

public section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Duo

variable {W x y a b : ℚ}

theorem fast {W x y a b : ℝ} (h : Allowed W x y a b) (n : ℕ) :
    history W x y a b n * (1 + n*(y-1)) ≤ 1 := by
  have hr : a/((turn x y a b)-x) ≤ 1/y := by
    rw [div_le_div_iff₀ h.turn_gap h.yp, one_mul]
    exact (mul_le_mul_of_nonneg_left h.turn_ge h.ap.le).trans h.turn_cap
  have h₁ := (h.hist_le n).1.trans
    (pow_le_pow_left₀ (div_pos h.ap h.turn_gap).le hr n)
  rw [div_pow,one_pow,le_div_iff₀ (pow_pos h.yp n)] at h₁
  have h₂ := one_add_mul_le_pow (show -2 ≤ y-1 by linarith only [h.wy]) n
  rw [add_sub_cancel] at h₂
  exact (mul_le_mul_of_nonneg_left h₂ (h.hist_pos n).le).trans h₁

theorem enough (h : Allowed W x y a b) (hb : 0 < b) :
    a*ratHistory W x y a b (steps y a b) ≤ b := by
  let n := steps y a b
  have hy : 1 < y := by exact_mod_cast h.wy
  have ha : a ≤ (n:ℚ)*((y-1)*b) :=
    (div_le_iff₀ (mul_pos (sub_pos.mpr hy) hb)).mp (Nat.le_ceil _)
  have h₁ := fast h n
  rw [← cast_history] at h₁
  have h₂ : ratHistory W x y a b n * (1 + n*(y-1)) ≤ 1 := by exact_mod_cast h₁
  have hc : 0 ≤ ratHistory W x y a b n := by
    have hp := (h.hist_pos n).le
    rw [← cast_history] at hp
    exact_mod_cast hp
  change a*ratHistory W x y a b n ≤ b
  linarith only [mul_le_mul_of_nonneg_right ha hc,
    mul_le_mul_of_nonneg_right h₂ hb.le,mul_nonneg hc hb.le]

theorem feasible_iff : valid W x y a b ↔
    1 ≤ x ∧ x < y ∧ y < W ∧ (two W x y a b).Nonempty := by
  unfold valid
  refine and_congr_right fun hx => and_congr_right fun hy => and_congr_right fun hw => ?_
  have h₁ : 1 ≤ (x:ℝ) := by exact_mod_cast hx
  have h₂ : (x:ℝ) < y := by exact_mod_cast hy
  have h₃ : (y:ℝ) < W := by exact_mod_cast hw
  rw [pair_test _ _ _ _ _ h₁ h₂ h₃]
  norm_cast

end Sumsets.Spectra.Duo
