module

public import SpectrumPassData

/-! Both the repeated ratio and the final one respect all three floors and rates. -/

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

theorem normal : Endpoints H.book d := by
  refine ⟨⟨le_rfl,?_⟩,fun i hi he => ((H.pos hi).ne' he).elim⟩
  intro i hi ha
  have h := Data.supply hi
  refine ⟨h,H.hi.le.trans ?_⟩
  rw [Duo.criterion (Data.sep hi ha h) (Data.one hi |>.trans_lt (Data.below hi))]
  have hc := H.cg
  rcases H.split hi with rfl|rfl|rfl <;> rcases H.family with rfl|rfl <;>
    norm_num [Family.D,first,second,book,row,y] at hc ⊢ <;> linarith only [hc]

theorem shield {i : ℝ} (hi : i ∈ H.book.I)
    (hu : H.book.a i*F.endRatio d θ n ≤ F.T d θ n-i) :
    H.book.a i * F.T d θ n ≤ F.T d θ n-i ∧ d ≤ value i (H.book.a i) (F.T d θ n) := by
  have hp := H.pos hi
  have hb := (mul_le_mul_of_nonneg_left H.expands.le hp.le).trans hu
  refine ⟨hb,(Duo.criterion (Data.sep hi hp hb) (H.tp n)).mpr ?_⟩
  have e : 2-d*(1+F.T d θ n) = F.S d θ n := by linarith only [H.charge H.index]
  rw [e]
  linarith only [mul_le_mul_of_nonneg_left hu (H.sp n).le,
    congrArg (H.book.a i * ·) H.last_cost]

theorem cover_x : F.a*F.endRatio d θ n ≤ F.T d θ n-F.x :=
  (mul_le_mul_of_nonneg_left H.short.le H.ap.le).trans_eq (H.spread n)

theorem cover_y : F.b*F.endRatio d θ n ≤ F.T d θ n-F.y :=
  (mul_le_mul_of_nonneg_left H.short.le H.bp.le).trans (H.y_length (H.ts n).le)

theorem final_permit : Permit H.book d (F.T d θ n) := by
  refine ⟨H.bound le_rfl,fun i hi _ => H.shield hi ?_⟩
  rcases H.split hi with rfl|rfl|rfl
  · rw [H.ax]; exact H.cover_x
  · rw [H.ay]; exact H.cover_y
  rw [H.az,H.bill]

end Drive
end Sumsets.Spectra.Three
