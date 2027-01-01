module

public import SpectrumMovingStep

/-! The terminal error contributes an exact term to each endpoint in the original N units. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Intervals
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {N M A B d e c b x y t a : ℝ} {i j n m : ℕ}

@[expose] def normalized (d : ℝ) (n : ℕ) := second.Q d 1 n/second.ell^n
@[expose] def scaled (d : ℝ) (n : ℕ) := rho^n * invDiff d

theorem times (h : Drive second d c 1 n) :
    normalized d n * (big d-second.T d 1 n) =
      leftBase d ^ n * (big d-second.T d 1 0) ∧
    normalized d n * (second.T d 1 n-small d) =
      (rightBase d ^ n * (2-second.σ+H d)) * scaled d n := by
  obtain ⟨h₁,h₂⟩ := moving_iterate h n
  rw [(base_id d).1,mul_pow] at h₂
  rw [(base_id d).2,mul_pow,mul_pow] at h₁
  have hp := (pow_pos ell_pos n).ne'
  unfold normalized scaled
  constructor
  · rw [div_mul_eq_mul_div,div_eq_iff hp]
    linear_combination h₂
  rw [div_mul_eq_mul_div,div_eq_iff hp,h₁,initial_diff h.dp]
  unfold small
  ring

theorem exact_ratio (h : Drive second d c 1 n) :
    (big d-second.T d 1 0)/(big d-5) = L₀+invDiff d*adjust d := by
  have ht : 0 < big d-5 := sub_pos.mpr (move (parameters h).1 h.hi).2.2
  have he : L₀*(peak-5)=peak-second.u := by
    rw [L₀,mul_comm _ (peak-5),mul_div_cancel₀]
    · rfl
    norm_num [peak]
  rw [initial_diff h.dp,adjust,← mul_div_assoc,← sub_eq_iff_eq_add',div_sub' ht.ne',div_left_inj₀ ht.ne']
  unfold big
  linear_combination -he

theorem last_change (h : edge n a N) :
    8352*a*second.Q (dim N) 1 n*(second.T (dim N) 1 n-5) =
      36*second.endRatio (dim N) 1 n := by
  have hc : qOf N*cOf N = 1/232 := by
    have hp : 0 < N-6 := by linarith only [h.1]
    unfold qOf cOf
    field_simp
    ring
  rw [(drive_cross h.2.1 (large h.1).1).bill,mul_assoc 8352,h.2.2.symm]
  linear_combination 8352*second.endRatio (dim N) 1 n *hc

theorem exact_endpoint (h : edge n a N) :
    N = 6 + 8352*a*(second.ell^n*leftBase (dim N)^n*(L₀+invDiff (dim N)*adjust (dim N))) +
      36*second.endRatio (dim N) 1 n/(big (dim N)-5) := by
  have H' := h.2.1
  have ht := sub_pos.mpr (move (parameters H').1 H'.hi).2.2
  have he := (moving_iterate H' n).2
  rw [(base_id _).1,mul_pow] at he
  have hn := h.2.2
  rw [qOf,div_eq_iff (by norm_num)] at hn
  rw [← exact_ratio H',← mul_div_assoc,← mul_div_assoc,← last_change h]
  rw [add_assoc 6,← add_div,← sub_eq_iff_eq_add',eq_div_iff ht.ne']
  linear_combination (big (dim N)-5)*hn+8352*a*he

end Sumsets.Spectra.IntegerFamily.Intervals
