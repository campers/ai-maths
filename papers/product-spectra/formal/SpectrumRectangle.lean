module

public import SpectrumTailQuestion
public import SpectrumDrive

/-! Uniform bounds throughout the closed rectangle of rates and first-jump parameters. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {d e θ φ c b N : ℝ} {n j : ℕ}


@[expose] def domain := Icc second.low second.D
@[expose] def unit := Icc (0:ℝ) 1
@[expose] def rangeC := Ioc (0:ℝ) (1/1856)

theorem ends_lt : second.low < second.D := by norm_num [second,Family.D,low]
theorem left_end : second.low ∈ domain := left_mem_Icc.mpr ends_lt.le
theorem right_end : second.D ∈ domain := right_mem_Icc.mpr ends_lt.le
theorem zero_param : (0:ℝ) ∈ unit := left_mem_Icc.mpr zero_le_one
theorem full_param : (1:ℝ) ∈ unit := right_mem_Icc.mpr zero_le_one
theorem large (h : 66822 ≤ N) : cOf N ∈ rangeC ∧ 8 ≤ qOf N ∧ second.g/cOf N = qOf N := by
  have hp : 0 < N-6 := by linarith only [h]
  unfold cOf qOf
  refine ⟨⟨div_pos (by norm_num) hp, (div_le_iff₀ hp).mpr (by linarith only [h])⟩,
    by linarith only [h],?_⟩
  rw [div_div_eq_mul_div]
  norm_num [second]; ring

theorem dp (h : d ∈ domain) : 0 < d := lt_of_lt_of_le (by norm_num [second,low]) h.1
theorem du (h : d ∈ domain) : d < 1 := lt_of_le_of_lt h.2 (by norm_num [second,Family.D])
theorem du' (h : d ∈ domain) : d ≤ 65455/308473 :=
  h.2.trans (by norm_num [second,Family.D])

theorem high {s : ℝ} (h : d ∈ domain) (hs : s ≤ second.σ) :
    second.u ≤ (2-s)/d-1 := by
  rw [le_sub_iff_add_le,le_div_iff₀ (dp h)]
  norm_num [second] at hs ⊢
  linarith only [du' h,hs]

theorem head_bounds (h : d ∈ domain) (he : θ ∈ unit) :
    second.u ≤ second.headRatio d θ ∧ second.headRatio d θ ≤ second.t d 0 := by
  have ht : second.u ≤ second.t d 0 := high h le_rfl
  rw [headRatio]
  exact ⟨le_add_of_nonneg_right (mul_nonneg he.1 (sub_nonneg.mpr ht)),
    by linarith only [mul_le_mul_of_nonneg_right he.2 (sub_nonneg.mpr ht)]⟩

theorem ell_value : second.ell = 414/95 := by norm_num [ell,len,second]
theorem ell_pos : 0 < second.ell := by rw [ell_value]; norm_num

theorem len_eq (t : ℝ) : second.len t = 4*(t-3) := by
  change (t-3)/(1/4) = _
  ring

theorem len_mono : StrictMono second.len := by
  intro a b h
  rw [len_eq,len_eq]; linarith only [h]

theorem strip (h : d ∈ domain) (he : θ ∈ unit) (n : ℕ) :
    1/4 < second.S d θ n ∧ second.S d θ n ≤ second.σ ∧ second.u ≤ second.T d θ n := by
  induction n with
  | zero =>
    rw [T_start,S]
    exact ⟨by norm_num [second],le_rfl,(head_bounds h he).1⟩
  | succ k ih =>
    have hl : 414/95 ≤ second.len (second.T d θ k) :=
      ell_value.symm.le.trans (len_mono.monotone ih.2.2)
    have hp := lt_of_lt_of_le (by norm_num : (0:ℝ) < 414/95) hl
    have hs := ih.2.1
    have hn : second.S d θ k+second.x-1 ≤ (second.σ-1/4)*second.len (second.T d θ k) := by
      change second.S d θ k+3-1 ≤ (587/638-1/4)*_
      change second.S d θ k ≤ 587/638 at hs
      linarith only [hl,hs]
    have ha : 1/4 < second.S d θ (k+1) := by
      rw [S_step]
      change 1/4 < 1/4+(second.S d θ k+3-1)/_
      exact lt_add_of_pos_right _ (div_pos (by linarith only [ih.1]) hp)
    have hb : second.S d θ (k+1) ≤ second.σ := by
      rw [S_step,← le_sub_iff_add_le',div_le_iff₀ hp]
      exact hn
    rw [T_pos_index (Nat.succ_pos k)]
    exact ⟨ha,hb,high h hb⟩

end Sumsets.Spectra.IntegerFamily
