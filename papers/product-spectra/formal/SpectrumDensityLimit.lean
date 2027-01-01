module

public import SpectrumSparse

/-! An additive error of 38 after multiplication by log ℓ suffices for the restricted limit. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Distribution

theorem fixed_error {N : ℕ} (h : 66822 ≤ N) (he : ¬drops N) :
    2*Real.log N-38 ≤ exponent N * Real.log (414/95) ∧
    exponent N * Real.log (414/95) ≤ 2*Real.log N := by
  obtain ⟨m,a,b,r,hm,hb,hl,hu,_,hz,_⟩ := upper N h
  have hd : exponent N = 2*m := by
    by_contra hn
    exact he ⟨h,m,a,b,r,hm,hb,hl,hu,hz,hn⟩
  have hp : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have h₁ := Real.log_le_log (by positivity) hl
  have h₂ := Real.log_le_log hp hu
  rw [Real.log_pow] at h₁
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at h₂
  have h₃ := log_base_two (m:=19) (by norm_num : (0:ℝ) < 500000) (by norm_num)
  rw [Nat.cast_ofNat] at h₃
  rw [hd,Nat.cast_mul,Nat.cast_ofNat]
  constructor <;> linarith only [h₁,h₂,h₃]

theorem density (h : Count) : Density := by
  refine ⟨zero_density h,?_⟩
  have hl : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht := (hl.const_div_atTop (38/Real.log (414/95))).const_sub (2/Real.log (414/95))
  rw [sub_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (ht.mono_left inf_le_left) tendsto_const_nhds ?_ ?_
  · rw [eventually_inf_principal]
    filter_upwards [eventually_ge_atTop 66822] with N hn hd
    have hp := Real.log_pos (show (1:ℝ) < N by exact_mod_cast (show 1 < N by omega))
    have hv := log_ell
    field_simp
    linarith only [(fixed_error hn hd).1]
  rw [eventually_inf_principal]
  filter_upwards [eventually_bounds] with N hN _ using hN.2

theorem conditional : Conditional := by
  intro h z
  have hc := count h z
  exact ⟨hc,density hc⟩

end Sumsets.Spectra.IntegerFamily.Distribution
