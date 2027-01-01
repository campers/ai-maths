module

public import SpectrumDefect

/-! Bounds for the one-step error and the telescoping estimate (19), valid also across transitions. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {d θ c : ℝ} {n k : ℕ}

variable (H : Drive second d c θ n)
include H


theorem parameters : 1/6 < d ∧ d < 1/4 ∧ 0 < gap d := by
  exact ⟨lt_trans (by norm_num [second,low]) H.lo,
    H.hi.trans (by norm_num [second,Family.D]),sub_pos.mpr H.hi⟩

theorem range_t (hk : k < n) : 4 < second.T d θ k ∧ second.T d θ k < 5 :=
  ⟨lt_trans (by norm_num [second]) (H.ts k),H.before hk⟩

theorem defect_bounds (hk : k < n) :
    gap d ≤ defect (second.T d θ k) (second.T d θ (k+1)) ∧
    defect (second.T d θ k) (second.T d θ (k+1)) ≤ 144*gap d := by
  have hu := (parameters H).2.2
  have hl : 1/9 ≤ 4*d*second.D := by
    rw [fixed_data.1]
    linarith only [(parameters H).1]
  have hh : 4*d*second.D ≤ 1 := by
    rw [fixed_data.1]
    linarith only [(parameters H).2.1]
  have hp := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/9) hl
  obtain ⟨h₁,h₂⟩ := range_t H hk
  have h₃ := slack_bounds H k
  have h₄ : 0 < second.D := H.dp.trans H.hi
  have h₅ : second.D < 1 := by norm_num [second,Family.D]
  constructor <;> apply le_of_mul_le_mul_left _ hp <;> rw [perturb H k]
  · linarith only [mul_le_mul_of_nonneg_right hh hu.le,hu,
      mul_nonneg h₄.le h₃.1,mul_le_mul_of_nonneg_left h₁.le hu.le]
  linarith only [mul_le_mul_of_nonneg_right hl hu.le,
    mul_le_mul_of_nonneg_right h₅.le h₃.1,h₃.2,mul_le_mul_of_nonneg_left h₂.le hu.le]

theorem telescope (hk : k < n) :
    (v-second.T d θ (k+1))*second.len (second.T d θ k) ≤
      second.ell*(v-second.T d θ k) := by
  have hh := ((parameters H).2.2).le.trans (defect_bounds H hk).1
  rw [defect] at hh
  rw [len_eq,fixed_data.2.1]
  linarith only [hh]

theorem time_cap (h : k ≤ n) :
    (v-second.T d θ k)*second.Q d θ k ≤ second.ell^k*(v-second.u) := by
  induction k with
  | zero =>
    rw [Q,mul_one,pow_zero,one_mul]
    exact sub_le_sub_left (H.ts 0).le _
  | succ j ih =>
    have h₁ := mul_le_mul_of_nonneg_right (telescope H h) (H.pp j).le
    have h₂ := mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le h)) ell_pos.le
    rw [Q,pow_succ]
    linarith only [h₁,h₂]

theorem time_upper : second.Q d θ n ≤ 2*second.ell^n := by
  have h₁ : second.T d θ n ≤ 201/40 := H.within.trans (by norm_num [second])
  have h₂ : v-second.u ≤ 2*(v-201/40) := by norm_num [v,second]
  apply le_of_mul_le_mul_left _ (by norm_num [v] : 0 < v-201/40)
  linarith only [time_cap H le_rfl,mul_le_mul_of_nonneg_right h₁ (H.pp n).le,
    mul_le_mul_of_nonneg_left h₂ (pow_pos ell_pos n).le]

end Sumsets.Spectra.IntegerFamily
