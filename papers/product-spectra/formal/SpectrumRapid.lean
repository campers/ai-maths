module

public import SpectrumMovingFixed

/-! Algebra of the error estimates used for the moving endpoints. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Intervals
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {N M A B d e c b x y t a : ℝ} {i j n m : ℕ} {f g : ℕ → ℝ}

/-- The weight required for a vanishing absolute remainder in the transition width. -/
@[expose] def speed (n : ℕ) : ℝ := scale n*n

theorem scale_pos (n : ℕ) : 0 < scale n := pow_pos (zero_lt_one.trans ell_rho) _

theorem speed_pos (hn : 1 ≤ n) : 1 ≤ speed n :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ ell_rho.le) (by exact_mod_cast hn)

/-- Convergence with error o(1/speed). -/
structure Rapid (f : ℕ → ℝ) (a : ℝ) : Prop where
  tends : Tendsto f atTop (𝓝 a)
  bound : Tendsto (fun n => speed n*(f n-a)) atTop (𝓝 0)

theorem rapid_of (h : Tendsto (fun n => speed n*(f n-a)) atTop (𝓝 0)) :
    Rapid f a := by
  refine ⟨?_,h⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_
    (show Tendsto (fun n => ‖speed n*(f n-a)‖) atTop (𝓝 0) by simpa using h.norm)
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [norm_mul,Real.norm_of_nonneg (zero_le_one.trans (speed_pos hn))]
  exact le_mul_of_one_le_left (norm_nonneg _) (speed_pos hn)

theorem rapid_const (a : ℝ) : Rapid (fun _ => a) a :=
  ⟨tendsto_const_nhds,by simp⟩

theorem Rapid.congr (h : Rapid f a) (he : f =ᶠ[atTop] g) : Rapid g a := by
  apply rapid_of
  exact h.bound.congr' (he.mono fun n hn => by simp only [hn])

theorem Rapid.sub (h : Rapid f a) (k : Rapid g b) : Rapid (fun n => f n-g n) (a-b) := by
  apply rapid_of
  refine (show Tendsto (fun n => speed n*(f n-a)-speed n*(g n-b)) atTop (𝓝 0)
    by simpa only [sub_zero] using h.bound.sub k.bound).congr' ?_
  exact Eventually.of_forall fun n => by ring

theorem Rapid.add (h : Rapid f a) (k : Rapid g b) : Rapid (fun n => f n+g n) (a+b) := by
  apply rapid_of
  refine (show Tendsto (fun n => speed n*(f n-a)+speed n*(g n-b)) atTop (𝓝 0)
    by simpa only [add_zero] using h.bound.add k.bound).congr' ?_
  exact Eventually.of_forall fun n => by ring

theorem Rapid.mul (h : Rapid f a) (k : Rapid g b) : Rapid (fun n => f n*g n) (a*b) := by
  apply rapid_of
  have ht := (h.bound.mul k.tends).add (k.bound.const_mul a)
  rw [zero_mul,mul_zero,add_zero] at ht
  exact ht.congr' (Eventually.of_forall fun n => by ring)

theorem Rapid.div (h : Rapid f a) (k : Rapid g b) (hb : b ≠ 0) :
    Rapid (fun n => f n/g n) (a/b) := by
  apply rapid_of
  have ht := ((h.bound.mul_const b).sub (k.bound.mul_const a)).div
    (k.tends.mul_const b) (mul_ne_zero hb hb)
  rw [zero_mul,zero_mul,sub_zero,zero_div] at ht
  refine ht.congr' ?_
  filter_upwards [k.tends.eventually_ne hb] with n hn
  simp only [Pi.div_apply]
  field_simp
  ring

theorem rapid_solve (h : Rapid (fun n => f n*g n) a) (k : Rapid g b) (hb : b ≠ 0) :
    Rapid f (a/b) := by
  apply (h.div k hb).congr
  filter_upwards [k.tends.eventually_ne hb] with n hn
  exact mul_div_cancel_right₀ _ hn

theorem Rapid.unweight (h : Rapid f a) :
    Tendsto (fun n => scale n*(f n-a)) atTop (𝓝 0) := by
  have ht := h.bound.mul (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  rw [mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hp : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  simp only [speed,Function.comp_apply]
  field_simp

end Sumsets.Spectra.IntegerFamily.Intervals
