module

public import SpectrumPlace

/-! A single short interval and the sum of all earlier ones have comparable counts. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Intervals
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {N M A B d e c b x y t a : ℝ} {i j n m : ℕ}

theorem speed_limit : Tendsto speed atTop atTop := by
  apply tendsto_atTop_mono' _ _ (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards with n
  exact le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ ell_rho.le)

theorem speed_step (n : ℕ) :
    speed n*(second.ell/rho) ≤ speed (n+1) := by
  simp only [speed,scale,pow_succ,Nat.cast_add,Nat.cast_one]
  linarith only [pow_pos (zero_lt_one.trans ell_rho) (n+1) |>.trans_eq (pow_succ _ _)]

theorem speed_upper (hn : 1 ≤ n) :
    speed (n+1) ≤ 2*(second.ell/rho)*speed n := by
  have hh : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp := mul_le_mul_of_nonneg_left hh (pow_pos (zero_lt_one.trans ell_rho) (n+1)).le
  rw [pow_succ] at hp
  simp only [speed,scale,pow_succ,Nat.cast_add,Nat.cast_one]
  linarith only [hp]

theorem inside_bounds :
    ∀ᶠ n in atTop, slope/2*speed n ≤ ((inside n).card:ℝ) ∧
      ((inside n).card:ℝ) ≤ (slope+intercept+2)*speed n := by
  have hp := constants.1
  have hi : 0 ≤ intercept := by
    have h := constants.2
    rw [div_eq_iff hp.ne'] at h
    rw [h];positivity
  filter_upwards [width_count.2.1 1 one_pos,eventually_ge_atTop 1,
    speed_limit.eventually (eventually_ge_atTop (4/slope))] with n h hn hs
  have hl := (div_le_iff₀ hp).mp hs
  have hf := speed_pos hn
  have he : scale n ≤ speed n := le_mul_of_one_le_right (scale_pos n).le (by exact_mod_cast hn)
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  have ht : prediction n = slope*speed n + intercept*scale n := by rw [prediction,speed];ring
  rw [ht] at h₁ h₂
  constructor
  · linarith only [h₁,hl,mul_nonneg hi (scale_pos n).le]
  linarith only [h₂,hf,mul_le_mul_of_nonneg_left he hi]

@[expose] def total (n : ℕ) := ∑ j ∈ Finset.range (n+1), ((inside j).card:ℝ)

theorem total_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, total n ≤ C*speed n := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 inside_bounds
  let g := second.ell/rho
  let U := slope+intercept+2
  let M := max m 1
  let C := max (1+total M) (U*g/(g-1))
  have ht : 0 ≤ total M := Finset.sum_nonneg (fun j _ => Nat.cast_nonneg _)
  have h₁ : 1+total M ≤ C := le_max_left _ _
  have hp : 0 < C := by linarith only [h₁,ht]
  have hg : 1 < g := ell_rho
  have h₂ : U*g ≤ C*(g-1) := (div_le_iff₀ (sub_pos.mpr hg)).mp (le_max_right _ _)
  refine ⟨C,hp,eventually_atTop.2 ⟨M,?_⟩⟩
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    exact (show total M ≤ C by linarith only [h₁]).trans
      (le_mul_of_one_le_right hp.le (speed_pos (le_max_right _ _)))
  | succ n hn ih =>
    have he : total (n+1) = total n + ((inside (n+1)).card:ℝ) := Finset.sum_range_succ _ _
    have hu : ((inside (n+1)).card:ℝ) ≤ U*speed (n+1) :=
      (hm (n+1) (le_trans (le_max_left _ _) (hn.trans (Nat.le_succ n)))).2
    have hv : speed n*g ≤ speed (n+1) := speed_step n
    have hs := (zero_le_one.trans (speed_pos (Nat.le_add_left 1 n)))
    rw [he]
    apply le_of_mul_le_mul_right _ (zero_lt_one.trans hg)
    linarith only [mul_le_mul_of_nonneg_right ih (zero_lt_one.trans hg).le,
      mul_le_mul_of_nonneg_right hu (zero_lt_one.trans hg).le,
      mul_le_mul_of_nonneg_left hv hp.le,mul_le_mul_of_nonneg_right h₂ hs]

end Sumsets.Spectra.IntegerFamily.Intervals
