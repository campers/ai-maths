module

public import SpectrumTransitionPower

/-! The union of the open transitions has natural density zero. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Intervals
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {N M A B d e c b x y t a : ℝ} {i j n m : ℕ}

theorem transitions_sparse :
    Tendsto (fun Y : ℕ => ((transitions Y).card:ℝ)/Y) atTop (𝓝 0) := by
  obtain ⟨c,C,_,hC,h⟩ := through
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt 1
    (lt_trans (by norm_num) rho_gt)).const_mul C
  rw [mul_zero] at ht
  rw [Metric.tendsto_nhds]
  intro ε he
  have hε : ∀ᶠ n : ℕ in atTop, C*((n:ℝ)/rho^n) < ε := by
    simpa only [pow_one] using ht.eventually (gt_mem_nhds he)
  obtain ⟨m,hm⟩ := eventually_atTop.1 (h.and hε)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (start (max m 2)))] with Y hy
  obtain ⟨n,hn,hl,hu⟩ := place (le_max_right _ _) hy
  have ht := hm n ((le_max_left _ _).trans hn)
  have h₁ := (ht.1 Y ⟨hl,hu⟩).2
  have h₂ := (timespan ((le_max_right _ _).trans hn) hl hu).1
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  apply lt_of_le_of_lt _ ht.2
  have hp := pow_pos ell_pos n
  apply le_trans (div_le_div₀ ((Nat.cast_nonneg _).trans h₁) h₁ hp h₂)
  rw [speed,scale,div_pow]
  have hh := rho_pos
  field_simp
  exact le_rfl

theorem transition_count : TransitionCount := ⟨through_order,transitions_sparse⟩

end Sumsets.Spectra.IntegerFamily.Intervals
