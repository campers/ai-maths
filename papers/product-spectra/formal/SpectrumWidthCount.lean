module

public import SpectrumWidthCountQuestion
public import SpectrumWidthLaw

/-! The integer count differs from the two-term prediction by at most 1 + o(1). -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Intervals
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {N M A B d e c b x y t a : ℝ} {i j n m : ℕ}

theorem finish_nonneg (hn : 2 ≤ n) : 0 ≤ finish n :=
  le_trans (by norm_num) (last_edge hn).1

theorem inside_iff (hn : 2 ≤ n) (N : ℕ) :
    N ∈ inside n ↔ finish n < (N:ℝ) ∧ (N:ℝ) < start (n+1) := by
  rw [inside,Finset.mem_Ico,Nat.lt_ceil,Nat.succ_le_iff,Nat.floor_lt (finish_nonneg hn)]

theorem rounding (hn : 2 ≤ n) : |((inside n).card:ℝ)-width n| ≤ 1 := by
  have hu := finish_nonneg hn
  have hh := hu.trans (last_lt hn).le
  have he : ⌊finish n⌋₊+1 ≤ ⌈start (n+1)⌉₊ :=
    Nat.succ_le_iff.mpr ((Nat.floor_lt hu).mpr ((last_lt hn).trans_le (Nat.le_ceil _)))
  rw [inside,Nat.card_Ico,Nat.cast_sub he,Nat.cast_add,Nat.cast_one,width,abs_le]
  constructor
  · linarith only [Nat.le_ceil (start (n+1)),Nat.floor_le hu]
  linarith only [Nat.ceil_lt_add_one hh,Nat.lt_floor_add_one (finish n)]

theorem width_count : WidthCount := by
  refine ⟨fun _ hn => ⟨inside_iff hn,rounding hn⟩,?_,?_⟩
  · intro ε he
    filter_upwards [eventually_ge_atTop 2,second_width.eventually (Metric.ball_mem_nhds _ he)]
      with n hn ht
    have h : |width n-prediction n| < ε := by
      simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using ht
    exact (abs_sub_le _ (width n) _).trans (add_le_add (rounding hn) h.le)
  rw [← tendsto_natCast_atTop_iff (R:=ℝ)]
  apply tendsto_atTop_mono' _ _ (width_grows.atTop_add (tendsto_const_nhds (x:=(-1:ℝ))))
  filter_upwards [eventually_ge_atTop 2] with n hn
  linarith only [(abs_le.mp (rounding hn)).1]

end Sumsets.Spectra.IntegerFamily.Intervals
