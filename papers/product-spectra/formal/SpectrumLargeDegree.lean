module

public import SpectrumNearSharp

/-! Every sufficiently large index on the full-branch progression has degree within two of the ceiling. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees


theorem log_ell : 0 < Real.log (414/95) := Real.log_pos (by norm_num)

theorem eventually_degree : ∀ᶠ N : ℕ in atTop, 2 < exponent N := by
  have hg : 0 < gamma/22020 := div_pos gamma_pos (by norm_num)
  have ht : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 66822,ht.eventually (eventually_gt_atTop (2/(gamma/22020)))]
    with N hn he
  have hs := (div_lt_iff₀' hg).mp he
  exact_mod_cast (hs.trans_le (growth.2 N hn).1)

theorem dyadic_le (k : ℕ) : k < 2*2^k := by
  have := Nat.lt_two_pow_self (n:=k)
  omega

theorem eventually_sharp :
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, band N (2*2^k) →
      2*(2*2^k-1) ≤ exponent N ∧ exponent N ≤ 2*(2*2^k) := by
  obtain ⟨K,hK⟩ := eventually_atTop.1 eventually_degree
  filter_upwards [eventually_ge_atTop K] with k hk N hb
  have he := dyadic_le k
  have ht := (band_size hb (by omega)).1
  exact actual_factor k hb (hK N (by omega))

theorem eventually_bounds :
    ∀ᶠ N : ℕ in atTop, 0 ≤ (exponent N : ℝ)/Real.log N ∧
      (exponent N : ℝ)/Real.log N ≤ 2/Real.log (414/95) := by
  filter_upwards [eventually_ge_atTop 66822] with N hn
  have h := Real.log_pos (show (1:ℝ) < N by exact_mod_cast (show 1 < N by omega))
  exact ⟨div_nonneg (Nat.cast_nonneg _) h.le,(div_le_iff₀ h).mpr (growth.2 N hn).2⟩

end Sumsets.Spectra.IntegerFamily
