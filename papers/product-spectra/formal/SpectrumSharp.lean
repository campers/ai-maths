module

public import SpectrumLargeDegree

/-! The sharp upper limit follows without excluding factors of degree one or two. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees


theorem tail_majorant {b : ℝ} (hb : ∀ᶠ N : ℕ in atTop, (exponent N:ℝ)/Real.log N ≤ b) :
    2/Real.log (414/95) ≤ b := by
  obtain ⟨N,h₁,h₂⟩ := (eventually_bounds.and hb).exists
  have hpos := h₁.1.trans h₂
  by_contra! h
  have hp := sub_pos.mpr ((lt_div_iff₀ log_ell).mp h)
  obtain ⟨K,hK⟩ := exists_nat_gt ((2+19*b)/(2-b*Real.log (414/95)))
  obtain ⟨j,hj⟩ := eventually_atTop.1 hb
  obtain ⟨k,hk,hK',hj'⟩ :=
    (eventually_sharp.and ((eventually_ge_atTop K).and (eventually_ge_atTop j))).exists
  obtain ⟨M,hm⟩ := choose_band (2*2^k)
  have ht := dyadic_le k
  obtain ⟨hM,_,hl⟩ := band_size hm (by omega)
  have hc : (1:ℝ) < M := by
    have : 0 < (2:ℕ)^k := by positivity
    exact_mod_cast (show 1 < M by omega)
  have hu := (div_le_iff₀ (Real.log_pos hc)).mp (hj M (by omega))
  have hd : 2*(↑(2*2^k:ℕ) - (1:ℝ)) ≤ exponent M := by
    have hv : 2*(2*2^k) ≤ exponent M+2 := by have := (hk M hm).1; omega
    have hw : 2*(↑(2*2^k:ℕ) : ℝ) ≤ exponent M + 2 := by exact_mod_cast hv
    linarith only [hw]
  have hh : (K:ℝ) ≤ ↑(2*2^k:ℕ) := by exact_mod_cast (show K ≤ 2*2^k by omega)
  linarith only [(div_lt_iff₀ hp).mp (hK.trans_le hh),hd,hu,mul_le_mul_of_nonneg_left hl hpos]

theorem sharp : Sharp := by
  refine ⟨Eventually.of_forall (fun k => choose_band _),eventually_sharp,?_⟩
  have h₁ := eventually_bounds.mono fun _ h => h.1
  have h₂ := eventually_bounds.mono fun _ h => h.2
  exact le_antisymm (limsup_le_of_le (isCoboundedUnder_le_of_eventually_le atTop h₁) h₂)
    (le_limsup_of_le (isBoundedUnder_of_eventually_le h₂) (fun _ h => tail_majorant h))

end Sumsets.Spectra.IntegerFamily
