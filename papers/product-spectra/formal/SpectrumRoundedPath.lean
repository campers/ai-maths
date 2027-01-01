module

public import SpectrumGapLimits

/-! The two limiting values remain accessible after rounding to integers. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Intervals
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {N M A B d e c b x y t a : ℝ} {i j n m : ℕ}

/-- Round up inside the interval, truncating at the last permitted integer. -/
@[expose] def along (a : ℝ) (n : ℕ) : ℕ := min ⌊finish n⌋₊ ⌈endpoint n a⌉₊

theorem wide : ∀ᶠ n in atTop, 1 ≤ finish n-start n := by
  have hp : 0 < 8352*L₀*(second.ell-1) :=
    mul_pos (mul_pos (by norm_num) L₀_pos) (sub_pos.mpr ell_gt)
  have ht := first_width.pos_mul_atTop hp (tendsto_pow_atTop_atTop_of_one_lt ell_gt)
  have he : Tendsto (fun n => finish n-start n) atTop atTop :=
    ht.congr' (Eventually.of_forall fun n => div_mul_cancel₀ _ (pow_pos ell_pos n).ne')
  exact he.eventually (eventually_ge_atTop 1)

theorem within (ha : a ∈ Icc 1 second.ell) (hn : 2 ≤ n) :
    endpoint n a ∈ Icc (start n) (finish n) := by
  have H' : edge n a (endpoint n a) := (edge_iff hn ha).mpr rfl
  have G := H'.2.1
  have h := first_edge hn
  have g := last_edge hn
  constructor
  · by_contra! hl
    have ht := (error_strict G.index zero_le_one) H'.1 h.1 hl
    rw [edge_zero h,errorAt,exact_time H'.1 G,H'.2.2] at ht
    exact (sub_nonneg.mpr (mul_le_mul_of_nonneg_right ha.1 (G.pp n).le)).not_gt ht
  by_contra! hu
  have ht := (error_strict G.index ell_pos.le) g.1 H'.1 hu
  rw [edge_zero g,errorAt,exact_time H'.1 G,H'.2.2] at ht
  exact (sub_nonpos.mpr (mul_le_mul_of_nonneg_right ha.2 (G.pp n).le)).not_gt ht

theorem rounded_bounds (ha : a ∈ Icc 1 second.ell) :
    ∀ᶠ n in atTop, (along a n:ℝ) ∈ Icc (start n) (finish n) ∧
      |(along a n:ℝ)-endpoint n a| ≤ 1 := by
  filter_upwards [eventually_ge_atTop 2,wide] with n hn hg
  obtain ⟨hl,hu⟩ := within ha hn
  have hf := Nat.floor_le (finish_nonneg hn)
  have hf' := Nat.lt_floor_add_one (finish n)
  have hc := Nat.le_ceil (endpoint n a)
  have hc' := Nat.ceil_lt_add_one ((le_trans (by norm_num) (first_edge hn).1).trans hl)
  rw [along,Nat.cast_min,mem_Icc,abs_le]
  rcases min_choice (⌊finish n⌋₊:ℝ) (⌈endpoint n a⌉₊:ℝ) with h|h <;>
    rw [h] <;> constructor <;> constructor <;>
    linarith only [hg,hl,hu,hf,hf',hc,hc',min_le_left (⌊finish n⌋₊:ℝ) (⌈endpoint n a⌉₊:ℝ),
      min_le_right (⌊finish n⌋₊:ℝ) (⌈endpoint n a⌉₊:ℝ),h]

end Sumsets.Spectra.IntegerFamily.Intervals
