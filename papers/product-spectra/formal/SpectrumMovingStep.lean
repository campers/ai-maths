module

public import SpectrumMovingFixed

/-! Two exact products from the moving fixed points on a full trajectory. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Intervals
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {N M A B d e c b x y t a : ℝ} {i j n m : ℕ}

theorem moving_step (h : Drive second d c 1 n) (j : ℕ) :
    let x := second.T d 1 j
    let y := second.T d 1 (j+1)
    (x-3)*(y-small d) = (big d-3)*(x-small d) ∧
      (x-3)*(big d-y) = (small d-3)*(big d-x) := by
  have hv : slack d 1 j = 0 := by
    unfold slack
    linarith only [h.saturated (Or.inr rfl : 0 < j ∨ (1:ℝ) = 1)]
  have he : defect (second.T d 1 j) (second.T d 1 (j+1)) =
      invDiff d * (7/4*(second.T d 1 j-3)-1) := by
    have hp := perturb h j
    rw [hv,mul_zero,add_zero] at hp
    have hd := h.dp
    have hs := h.dp.trans h.hi
    unfold invDiff
    field_simp
    linear_combination hp
  have hq : H d*(separation+7/4*invDiff d+invDiff d*H d)=alpha :=
    response_eq (move (parameters h).1 h.hi).1.le
  unfold alpha separation at hq
  rw [defect,show v=peak from rfl] at he
  dsimp only
  unfold small big
  constructor
  · linear_combination he - invDiff d*hq
  linear_combination -he + invDiff d*hq

theorem base_id (d : ℝ) :
    4*(small d-3) = second.ell * leftBase d ∧
    4*(big d-3) = second.ell * rho * rightBase d := by
  have hu : 0 < second.u-3 := by norm_num [second]
  have hv : 0 < peak-3 := by norm_num [peak]
  rw [fixed_data.2.2.1,fixed_data.2.1,show v = peak from rfl]
  unfold small big leftBase rightBase
  constructor <;> field_simp <;> ring

theorem moving_iterate (h : Drive second d c 1 n) (k : ℕ) :
    second.Q d 1 k*(second.T d 1 k-small d) =
      (4*(big d-3))^k*(second.T d 1 0-small d) ∧
    second.Q d 1 k*(big d-second.T d 1 k) =
      (4*(small d-3))^k*(big d-second.T d 1 0) := by
  induction k with
  | zero => simp [Q]
  | succ k ih =>
    rw [Q,len_eq,pow_succ,pow_succ]
    obtain ⟨h₁,h₂⟩ := moving_step h k
    constructor
    · linear_combination 4*second.Q d 1 k*h₁+4*(big d-3)*ih.1
    linear_combination 4*second.Q d 1 k*h₂+4*(small d-3)*ih.2

end Sumsets.Spectra.IntegerFamily.Intervals
