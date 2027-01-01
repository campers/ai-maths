module

public import SpectrumPassRatios

/-! The optimal ratios up to and including the first z crossing. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Three
open Sumsets.Spectra.Many Family

variable {F : Family} {d c θ : ℝ} {n k : ℕ}

namespace Drive

variable (H : Drive F d c θ n)
include H

theorem saturated (h : 0 < k ∨ θ = 1) : F.S d θ k + d*(1+F.T d θ k) = 2 := by
  have he : F.T d θ k = (2-F.S d θ k)/d-1 := by
    rcases h with h|rfl
    · exact T_pos_index h
    exact full_ratio _ _ _
  rw [he,add_sub_cancel, mul_div_cancel₀ _ H.dp.ne']
  ring

theorem charge (h : 0 < k) : F.S d θ k + d*(1+F.T d θ k) = 2 := H.saturated (.inl h)

theorem charge_le (j : ℕ) : F.S d θ j + d*(1+F.T d θ j) ≤ 2 := by
  have h := H.ceiling j
  rw [le_sub_iff_add_le,le_div_iff₀ H.dp] at h
  linarith only [h]

theorem save (j : ℕ) :
    (F.S d θ (j+1) - F.a)*F.len (F.T d θ j) = F.S d θ j + F.x - 1 := by
  rw [S_step,add_sub_cancel_left]
  exact div_mul_cancel₀ _ (H.lp j).ne'

theorem spread (j : ℕ) : F.a*F.len (F.T d θ j) = F.T d θ j - F.x :=
  mul_div_cancel₀ _ H.ap.ne'

theorem balance (j : ℕ) :
    F.S d θ (j+1) * F.len (F.T d θ j) = F.S d θ j + F.T d θ j - 1 := by
  linarith only [H.spread j, H.save j]

theorem mono_t : StrictMono (F.T d θ) := by
  apply strictMono_nat_of_lt_succ
  intro j
  exact H.follows (H.drop j).2.2

theorem bound (hj : k ≤ n) : F.T d θ k ≤ F.W := by
  refine (H.mono_t.monotone hj).trans (H.within.trans ?_)
  rcases H.family with rfl|rfl <;> norm_num [first,second]

/-- Exceeding z once forces the next ratio outside the allowed window. -/
theorem before (hj : k < n) : F.T d θ k < F.z := by
  by_contra! hb
  have h₁ := (H.mono_t.monotone (show k+1 ≤ n from hj)).trans H.within
  have h₂ := mul_le_mul_of_nonneg_left h₁ H.dp.le
  have h₃ := mul_le_mul_of_nonneg_left hb H.dp.le
  have hk : (F.S d θ (k+1)-F.a)*(F.T d θ k-F.x) = F.a*(F.S d θ k+F.x-1) := by
    rw [← H.spread, mul_left_comm,H.save]
  have h₄ := mul_le_mul_of_nonneg_left (sub_le_sub_right hb F.x)
    (sub_nonneg.mpr (H.sa (k+1)).le)
  rw [hk] at h₄
  have h₅ := H.hi
  unfold Family.D at h₅
  have h₆ := H.charge_le k
  have h₇ := H.charge (Nat.succ_pos k)
  rcases H.family with rfl|rfl <;>
    norm_num [first,second] at h₂ h₃ h₄ h₅ h₆ h₇ <;>
    linarith only [h₂,h₃,h₄,h₅,h₆,h₇]

theorem pp (k : ℕ) : 0 < F.Q d θ k := by
  induction k with
  | zero => rw [Q]; exact zero_lt_one
  | succ j ih => rw [Q]; exact mul_pos ih (H.lp j)

theorem mono_p : StrictMono (F.Q d θ) := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [Q]
  exact lt_mul_of_one_lt_right (H.pp j) ((H.tp j).trans_le (H.sep j))

theorem expands : F.T d θ n < F.endRatio d θ n := by
  unfold endRatio
  rw [← sub_lt_iff_lt_add',lt_div_iff₀ (H.sp n)]
  exact mul_lt_of_lt_one_right (sub_pos.mpr (H.tp n)) (H.su n)

theorem rp : 0 < F.endRatio d θ n := (zero_lt_one.trans (H.tp n)).trans H.expands

theorem short : F.endRatio d θ n < F.len (F.T d θ n) := by
  rw [endRatio,← lt_sub_iff_add_lt',div_lt_iff₀ (H.sp n)]
  linarith only [H.balance n,mul_lt_mul_of_pos_right (H.drop n).2.2 (H.lp n)]

theorem cp : 0 < c := H.value_c.symm ▸ div_pos (sub_pos.mpr H.beyond) H.rp

theorem bill : c * F.endRatio d θ n = F.T d θ n-F.z :=
  (eq_div_iff H.rp.ne').mp H.value_c

theorem covered (hj : k ≤ n) : c * F.Q d θ k ≤ F.g := by
  rw [mul_comm]
  exact (le_div_iff₀ H.cp).mp ((H.mono_p.monotone hj).trans H.start)

theorem cg : c ≤ F.g := by simpa [Q] using H.covered (Nat.zero_le n)

theorem endpoint : F.g < c*(F.endRatio d θ n * F.Q d θ n) := (div_lt_iff₀' H.cp).mp H.room

theorem last_cost : F.S d θ n*F.endRatio d θ n = F.S d θ n+F.T d θ n-1 := by
  unfold endRatio
  rw [mul_add,mul_one,mul_div_cancel₀ _ (H.sp n).ne']
  ring

end Drive
end Sumsets.Spectra.Three
