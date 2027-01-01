module

public import SpectrumRapid

/-! The exponential saving ℓ/ρ² absorbs two powers of the index. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Intervals
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {N M A B d e c b x y t a : ℝ} {i j n m : ℕ} {f g : ℕ → ℝ}

/-- An eventual bound by a constant times ρ⁻ⁿ. -/
@[expose] def Decays (f : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, |f n| ≤ C/rho^n

theorem Decays.mul (h : Decays f) (k : Tendsto g atTop (𝓝 b)) :
    Decays (fun n : ℕ => f n*g n) := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C*(|b|+1),by positivity,?_⟩
  filter_upwards [h,k.abs.eventually (gt_mem_nhds (show |b| < |b|+1 by linarith))] with n hn hg
  rw [abs_mul,mul_div_right_comm]
  exact mul_le_mul hn hg.le (abs_nonneg _) ((abs_nonneg _).trans hn)

theorem Decays.const (h : Decays f) (b : ℝ) : Decays (fun n : ℕ => f n*b) :=
  h.mul tendsto_const_nhds

theorem Decays.div (h : Decays f) (b : ℝ) : Decays (fun n : ℕ => f n/b) := by
  simpa only [div_eq_mul_inv] using h.const b⁻¹

theorem Decays.weight (h : Decays f) (k : ℕ) :
    Tendsto (fun n : ℕ => (n:ℝ)^k * scale n * |f n|) atTop (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := h
  have hp := rho_pos
  have he := ell_pos
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one k
    (show 0 ≤ second.ell/rho^2 by positivity) small_rate).mul_const C
  rw [zero_mul] at ht
  refine squeeze_zero' (Eventually.of_forall fun n : ℕ => by unfold scale;positivity) ?_ ht
  filter_upwards [h] with n hn
  have hh := scale_pos n
  refine (mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ (n:ℝ)^k*scale n)).trans_eq ?_
  simp only [scale,div_pow,pow_right_comm rho 2 n]
  field_simp

theorem Decays.rapid (h : Decays f) : Rapid f 0 := by
  apply rapid_of
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine (h.weight 1).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [pow_one,mul_comm _ (scale n),sub_zero,norm_mul,
    Real.norm_of_nonneg (zero_le_one.trans (speed_pos hn)),Real.norm_eq_abs,speed]

theorem Decays.slow (h : Decays f) : Tendsto (fun n : ℕ => (n:ℝ)*|f n|) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun n : ℕ => by positivity) _ (h.weight 1)
  filter_upwards with n
  rw [pow_one]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ell_rho.le))
    (abs_nonneg _)

theorem Decays.squared (h : Decays f) :
    Tendsto (fun n : ℕ => second.ell^n*((n:ℝ)*|f n|)^2) atTop (𝓝 0) := by
  have hw := h.weight 2
  obtain ⟨C,hC,hf⟩ := h
  have he := ell_pos
  have ht := hw.mul_const C
  rw [zero_mul] at ht
  refine squeeze_zero' (Eventually.of_forall fun n : ℕ => by positivity) ?_ ht
  filter_upwards [hf] with n hn
  calc
    _ = second.ell^n*(n:ℝ)^2*|f n| * |f n| := by ring
    _ ≤ second.ell^n*(n:ℝ)^2*|f n| * (C/rho^n) := by gcongr
    _ = _ := by rw [scale,div_pow];ring

end Sumsets.Spectra.IntegerFamily.Intervals
