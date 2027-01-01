module

public import SpectrumRoundedPath

/-! The exponent and dimension limits for a strictly increasing sequence of integer partners. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Intervals
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {N M A B d e c b x y t a : ℝ} {i j n m : ℕ}

theorem rounded_scale (ha : a ∈ Icc 1 second.ell) :
    Tendsto (fun n : ℕ => (along a n:ℝ)/second.ell^n) atTop (𝓝 (8352*a*L₀)) := by
  have h : Tendsto (fun n => ((along a n:ℝ)-endpoint n a)/second.ell^n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have he := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop (tendsto_pow_atTop_atTop_of_one_lt ell_gt)
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ he
    filter_upwards [rounded_bounds ha] with n hn
    rw [norm_div,Real.norm_of_nonneg (pow_pos ell_pos n).le,Real.norm_eq_abs]
    exact div_le_div_of_nonneg_right hn.2 (pow_pos ell_pos n).le
  have hg := h.add (leading ha)
  rw [zero_add] at hg
  exact hg.congr' (Eventually.of_forall fun n => by rw [← add_div,sub_add_cancel])

theorem rounded_gap (ha : a ∈ Icc 1 second.ell) :
    Tendsto (fun n => rho^n*gap (dim (along a n))) atTop (𝓝 kappa) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' finish_gap start_gap
  · filter_upwards [eventually_ge_atTop 2,rounded_bounds ha] with n hn hs
    have hu := (first_edge hn).1.trans hs.1.1
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub_left (strict.monotoneOn hu (last_edge hn).1 hs.1.2) _) (pow_pos rho_pos n).le
  filter_upwards [eventually_ge_atTop 2,rounded_bounds ha] with n hn hs
  have hu := (first_edge hn).1.trans hs.1.1
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_left (strict.monotoneOn (first_edge hn).1 hu hs.1.1) _) (pow_pos rho_pos n).le

theorem realized (ha : a ∈ Icc 1 second.ell) : kappa*(8352*a*L₀)^gamma ∈ limits := by
  have ht := mixed (rounded_gap ha) (rounded_scale ha) (Eventually.of_forall fun n => Nat.cast_nonneg _)
  obtain ⟨m,hm⟩ := eventually_atTop.1 (rounded_bounds ha)
  let b := max m 2
  refine ⟨fun n => along a (n+b),strictMono_nat_of_lt_succ ?_,ht.comp (tendsto_add_atTop_nat b)⟩
  intro n
  have hn : m ≤ n+b := (le_max_left _ _).trans (Nat.le_add_left b n)
  have hh : 2 ≤ n+b := (le_max_right _ _).trans (Nat.le_add_left b n)
  have hu := (hm (n+b) hn).1.2
  have hl := (hm (n+b+1) (by omega)).1.1
  have hf := (hu.trans_lt (last_lt hh)).trans_le hl
  rw [show n+b+1=n+1+b by omega] at hf
  exact_mod_cast hf

end Sumsets.Spectra.IntegerFamily.Intervals
