module

public import SpectrumHeightInputs

/-! Initial data and the common terminal quadratic. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {K : Type*} [Field K] [Height.AdmissibleAbsValues K]

open Height

theorem branch_bound [CharZero K] {m : ℕ} {a b r c : ℚ} (hi : 1 ≤ m)
    (h : branches a b r c m) (hc : logHeight₁ (c:K) ≤ 32*m*wt K) :
    logHeight₁ (a:K) ≤ 10*wt K ∧ logHeight₁ (b:K) ≤ 11*wt K ∧
    logHeight₁ (r:K) ≤ 55*m*wt K := by
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · refine ⟨?_,?_,?_⟩
    · simpa using bits K 587 10 (by norm_num) (by norm_num)
    · simpa using bits K 1276 11 (by norm_num) (by norm_num)
    simp only [Rat.cast_zero,logHeight₁_zero]
    exact mul_nonneg (by positivity) (wt_nonneg K)
  refine ⟨?_,?_,?_⟩
  · simp [wt]
  · simpa using bits K 8 11 (by norm_num) (by norm_num)
  rw [shift]
  push_cast
  grw [logHeight₁_mul_le,logHeight₁_mul_le,logHeight₁_mul_le,divH,logHeight₁_pow]
  have hp := mul_le_mul_of_nonneg_left (bits K 16 4 (by norm_num) (by norm_num))
    (Nat.cast_nonneg m (α:=ℝ))
  have hr := bits K 7452 13 (by norm_num) (by norm_num)
  have hd := bits K 11 4 (by norm_num) (by norm_num)
  have hf := bits K 4 2 (by norm_num) (by norm_num)
  norm_num at hr hd hf hp
  have hm := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ m by exact_mod_cast hi) (wt_nonneg K)
  linarith only [hr,hd,hf,hp,hm,hc]

theorem Root.branch_height {N m : ℕ} {a b r c : ℚ} {s : ℝ} (H : Root N m a b r c s)
    (K : Type*) [Field K] [AdmissibleAbsValues K] [CharZero K] :
    logHeight₁ (a:K) ≤ 10*wt K ∧ logHeight₁ (b:K) ≤ 11*wt K ∧
    logHeight₁ (r:K) ≤ 55*m*wt K :=
  branch_bound H.index H.branch (H.input_height K)

theorem cost_height {s z c : K} (hn : 15-z ≠ 0)
    (he : (15-z)*s^2 - 4*(z-3+2*c)*s + 16*c = 0) :
    logHeight₁ s ≤ 17*wt K + 2*logHeight₁ z + 2*logHeight₁ c := by
  have he' : (15-z)*s^2 = 4*(z-3+2*c)*s + -(16*c) := by
    rw [← sub_eq_add_neg]
    exact sub_eq_iff_eq_add'.mp (eq_neg_of_add_eq_zero_left he) |>.trans (by ring)
  refine (quadraticH hn he').trans ?_
  rw [logHeight₁_neg]
  grw [subH,logHeight₁_mul_le,logHeight₁_mul_le,addH,subH,logHeight₁_mul_le]
  have ha := bits K 15 4 (by norm_num) (by norm_num)
  have hb := bits K 4 2 (by norm_num) (by norm_num)
  have hc := bits K 3 2 (by norm_num) (by norm_num)
  have hd := bits K 2 1 (by norm_num) (by norm_num)
  have he := bits K 16 4 (by norm_num) (by norm_num)
  norm_num at ha hb hc hd he
  linarith only [ha,hb,hc,hd,he]

end Sumsets.Spectra.IntegerFamily
