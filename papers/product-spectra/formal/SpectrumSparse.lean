module

public import SpectrumExceptionalCount

/-! The exceptional set has natural density zero. In particular its complement is unbounded. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Distribution

theorem tail_price :
    Tendsto (fun Y : ℕ => (Real.log Y)^4/Real.sqrt Y) atTop (𝓝 0) := by
  have ht : Tendsto (fun Y : ℕ => (Real.log Y)^8/(Y:ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 8 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hs := ht.sqrt
  rw [Real.sqrt_zero] at hs
  refine hs.congr fun Y => ?_
  rw [Real.sqrt_div (by positivity),show (Real.log Y)^8=((Real.log Y)^4)^2 by ring,
    Real.sqrt_sq (by positivity)]

theorem zero_density (H : Count) :
    Tendsto (fun Y : ℕ => ((exceptions Y).card:ℝ)/Y) atTop (𝓝 0) := by
  obtain ⟨B,_,h⟩ := H
  have ht := tail_price.const_mul B
  rw [mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun Y => by positivity) ?_ ht
  filter_upwards [eventually_ge_atTop 2] with Y hy
  have hp : 0 < (Y:ℝ) := by exact_mod_cast (show 0 < Y by omega)
  refine (div_le_div_of_nonneg_right (h Y hy) hp.le).trans_eq ?_
  have hs := Real.sqrt_pos.mpr hp
  have he := Real.sq_sqrt hp.le
  field_simp
  rw [he,mul_comm]

theorem arbitrarily_good (H : Count) : ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧ ¬drops N := by
  intro M
  obtain ⟨Y,hY,he⟩ := ((eventually_ge_atTop (2*M+2)).and
    ((zero_density H).eventually (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)))).exists
  have hp : 0 < (Y:ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hn : 2*(exceptions Y).card < Y := by
    have h := (div_lt_iff₀ hp).mp he
    exact_mod_cast (by linarith only [h] : 2*((exceptions Y).card:ℝ) < Y)
  by_contra! hall
  have hs : Finset.Icc (M+1) Y ⊆ exceptions Y := by
    classical
    intro N hN
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hN
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,hu⟩,hall N (by omega)⟩
  have hu := Finset.card_le_card hs
  rw [Nat.card_Icc] at hu
  omega

end Sumsets.Spectra.IntegerFamily.Distribution
