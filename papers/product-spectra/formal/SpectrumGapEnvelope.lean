module

public import SpectrumOscillationQuestion
public import SpectrumPlace

/-! Bounding the normalized gap on an interval by mixing data from its endpoints. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Intervals
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {N M A B d e c b x y t a : ℝ} {i j n m : ℕ}

theorem L₀_pos : 0 < L₀ := div_pos sep_pos (by norm_num [peak])

theorem kappa_pos : 0 < kappa := by
  have hd : 0 < second.D := by rw [fixed_data.1];norm_num
  have hu : 0 < 5-second.u := by norm_num [second]
  have hσ : 0 < 2-second.σ := by norm_num [second]
  exact mul_pos (pow_pos hd _) (div_pos (mul_pos L₀_pos hu) (add_pos hσ eta_pos))

theorem low_pos : 0 < lowLimit :=
  mul_pos kappa_pos (Real.rpow_pos_of_pos (mul_pos (by norm_num) L₀_pos) _)

theorem separated : lowLimit < rho*lowLimit :=
  lt_mul_of_one_lt_left low_pos (lt_trans (by norm_num) rho_gt)

theorem high_eq : kappa*(8352*second.ell*L₀)^gamma = rho*lowLimit := by
  have he : second.ell^gamma = rho := by simpa using ell_pow 1
  rw [show 8352*second.ell*L₀=second.ell*(8352*L₀) by ring,
    Real.mul_rpow ell_pos.le (mul_pos (by norm_num) L₀_pos).le,he,lowLimit]
  ring

theorem mixed {f g : ℕ → ℝ}
    (hf : Tendsto (fun n => rho^n*gap (dim (f n))) atTop (𝓝 a))
    (hg : Tendsto (fun n => g n/second.ell^n) atTop (𝓝 b))
    (hp : ∀ᶠ n in atTop, 0 ≤ g n) :
    Tendsto (fun n => gap (dim (f n))*(g n)^gamma) atTop (𝓝 (a*b^gamma)) := by
  refine (hf.mul (hg.rpow_const (Or.inr gamma_pos.le))).congr' ?_
  filter_upwards [hp] with n hn
  rw [Real.div_rpow hn (pow_pos ell_pos n).le,ell_pow]
  have hv := (pow_pos rho_pos n).ne'
  field_simp

theorem squeeze_gap (hA : 66822 ≤ A) (hx : x ∈ Icc A B) :
    gap (dim B)*A^gamma ≤ normalizedGap x ∧ normalizedGap x ≤ gap (dim A)*B^gamma := by
  have h₀ : 0 ≤ A := le_trans (by norm_num) hA
  have ha := hA.trans hx.1
  have hb := ha.trans hx.2
  have h₁ := strict.monotoneOn hA ha hx.1
  have h₂ := strict.monotoneOn ha hb hx.2
  have h₃ : 0 ≤ gap (dim B) := sub_nonneg.mpr (all_real _ hb).2.1.2.le
  have h₄ : 0 ≤ gap (dim A) := sub_nonneg.mpr (all_real _ hA).2.1.2.le
  refine ⟨?_,?_⟩
  · exact mul_le_mul (sub_le_sub_left h₂ _)
      (Real.rpow_le_rpow h₀ hx.1 gamma_pos.le) (Real.rpow_nonneg h₀ _)
      (h₃.trans (sub_le_sub_left h₂ _))
  exact mul_le_mul (sub_le_sub_left h₁ _)
    (Real.rpow_le_rpow (h₀.trans hx.1) hx.2 gamma_pos.le)
    (Real.rpow_nonneg (h₀.trans hx.1) _) h₄

end Sumsets.Spectra.IntegerFamily.Intervals
