module

public import SpectrumPassStart

/-! Follow the optimal itinerary up to the first crossing. The middle row keeps its running maximum. -/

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

omit H in
theorem x_at (j : ℕ) : (F.here d θ j).V F.x = F.a*F.Q d θ j := by simp [here]
omit H in
theorem y_at (j : ℕ) : (F.here d θ j).V F.y = F.midHeight d θ j := by
  simp [here,show F.y ≠ F.x from (show F.x < F.y by unfold y; linarith).ne']
theorem z_at (j : ℕ) : (F.here d θ j).V F.z = F.g := by
  have hxy : F.x < F.y := by unfold y; linarith
  simp [here,H.yz.ne',(hxy.trans H.yz).ne']

theorem floor (hj : k ≤ n) : (F.here d θ k).floors H.book := by
  intro i hi
  rcases H.split hi with rfl|rfl|rfl
  · rw [x_at,H.ax]; exact le_rfl
  · rw [H.ay,y_at]
    change F.b * F.Q d θ k ≤ _
    cases k with
    | zero => simp [Q,midHeight]
    | succ j =>
      rw [Q,midHeight]
      apply le_trans _ (le_max_right _ _)
      linarith only [mul_le_mul_of_nonneg_right (H.y_length (H.ts j).le) (H.pp j).le]
  rw [H.az,H.z_at]
  exact H.covered hj

theorem jump (hj : k ≤ n) {r : ℝ} (hr : r ≤ F.edge) :
    r ≤ F.T d θ k*F.Q d θ k ∧ H.book.growth*F.Q d θ k ≤ F.T d θ k*F.Q d θ k ∧
    F.T d θ k*F.Q d θ k ≤ H.book.W*F.Q d θ k ∧
    F.S d θ k*F.Q d θ k + d*(F.Q d θ k+F.T d θ k*F.Q d θ k) ≤ 2*F.Q d θ k := by
  have ht := H.uy.trans (H.ts k)
  have h₁ : 1 ≤ F.Q d θ k := by simpa [Q] using H.mono_p.monotone (Nat.zero_le k)
  rw [H.grows]
  exact ⟨(hr.trans H.edge_low).trans (ht.le.trans
    (le_mul_of_one_le_right (zero_le_one.trans (H.tp k).le) h₁)),
    mul_le_mul_of_nonneg_right ht.le (H.pp k).le,
    mul_le_mul_of_nonneg_right (H.bound hj) (H.pp k).le,
    by linarith only [mul_le_mul_of_nonneg_right (H.charge_le k) (H.pp k).le]⟩

theorem run_step (hj : k < n) {r : ℝ} (hr : r ≤ F.edge) :
    Step H.book d r (F.here d θ k) (F.here d θ (k+1)) := by
  obtain ⟨hu,hl,hw,hs⟩ := H.jump hj.le hr
  refine ⟨F.T d θ k*F.Q d θ k,H.pp k,hu,hl,hw,?_,H.floor hj.le,hs,?_,?_⟩
  · change _ ≤ F.Q d θ (k+1)
    rw [Q,mul_comm (F.Q _ _ _)]
    exact mul_le_mul_of_nonneg_right (H.sep k) (H.pp k).le
  · change F.S d θ (k+1)*F.Q d θ (k+1) = F.S d θ k*F.Q d θ k+F.T d θ k*F.Q d θ k-F.Q d θ k
    rw [Q]
    linarith only [congrArg (fun w => w*F.Q d θ k) (H.balance k)]
  intro i hi
  change _ = max _ (_-i*F.Q d θ k)
  rcases H.split hi with rfl|rfl|rfl
  · rw [x_at,x_at,Q]
    have hh := congrArg (fun w => w*F.Q d θ k) (H.spread k)
    rw [max_eq_right]
    · linarith only [hh]
    have h₁ := (H.tp k).trans_le (H.sep k)
    linarith only [hh,lt_mul_of_one_lt_right (mul_pos H.ap (H.pp k)) h₁]
  · rw [y_at,y_at,midHeight]
  rw [H.z_at,H.z_at,max_eq_left]
  linarith only [mul_lt_mul_of_pos_right (H.before hj) (H.pp k),H.gp]

theorem run (hk : k ≤ n) {r : ℝ} (hr : r ≤ F.edge) :
    Chain H.book d r k (F.here d θ 0) (F.here d θ k) := by
  induction k with
  | zero => exact .nil _
  | succ j ih => exact (ih (Nat.le_of_succ_le hk)).snoc (H.run_step hk hr)

end Drive
end Sumsets.Spectra.Three
