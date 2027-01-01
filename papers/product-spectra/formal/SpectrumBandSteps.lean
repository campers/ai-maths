module

public import SpectrumBandBuild

/-! Any time in the next interval has an admissible predecessor. Both larger heights remain unchanged. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Bands
open Sumsets.Spectra.Many

variable {c t u w : ℝ} {F : Family} {P R : Entry} {m k : ℕ}


theorem advance (hu : Reach F u) (hc : F.c ≤ u) (hl : 3*u ≤ w)
    (hr : w ≤ 3*u+3*F.c/4) (hw : w ≤ 1) : Reach F w := by
  obtain ⟨p,m,P,hp,h,ht,hf,h₃,h₄,hJ⟩ := hu
  let b := u+2*w/3
  let R : Entry := ⟨w,P.J+b-P.p,fun i => max (P.V i) (b-i*P.p)⟩
  have hb : R.V 3 = F.c/2 := by
    change max (P.V 3) (b-3*P.p) = _
    rw [h₃,ht,max_eq_left]
    unfold b; linarith only [hr]
  have hz : R.V 4 = F.c/3 := by
    change max (P.V 4) (b-4*P.p) = _
    rw [h₄,ht,max_eq_left]
    unfold b; linarith only [hr,hc,F.pos]
  have ha : 2/3*R.p ≤ R.V 1 := by
    change 2/3*w ≤ max (P.V 1) (b-1*P.p)
    apply le_max_of_le_right
    unfold b; linarith only [ht]
  refine ⟨p,m+1,R,hp,h.snoc ?_,rfl,floors hw ha hb hz,hb,hz,?_⟩
  · refine ⟨b,?_,?_,?_,?_,?_,hf,?_,rfl,fun _ _ => rfl⟩
    all_goals
      simp only [b,F.lambda,R,show F.data.W = 6 from rfl,ht]
      linarith only [hl,hr,hc,F.pos,hJ,ht]
  change P.J+b-P.p ≤ w
  unfold b; linarith only [hl,hJ]

theorem left_lower (F : Family) (k : ℕ) : F.c ≤ left F.c k :=
  le_mul_of_one_le_right F.pos.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3))

theorem ordered (F : Family) (k : ℕ) : left F.c k ≤ right F.c k := by
  induction k with
  | zero => rw [left_zero,right_zero];linarith only [F.pos]
  | succ k ih => rw [left_step,right_step];linarith only [F.pos,ih]

theorem reach (hl : left F.c k ≤ u) (hr : u ≤ right F.c k) (hu : u ≤ 1) : Reach F u := by
  induction k generalizing u with
  | zero =>
    rw [left_zero] at hl
    rw [right_zero] at hr
    exact start hl hr hu
  | succ k ih =>
    rw [left_step] at hl
    rw [right_step] at hr
    let s := min (right F.c k) (u/3)
    have hs : left F.c k ≤ s := le_min (ordered F k) (by linarith only [hl])
    have hb := (left_lower F k).trans hs
    have hh : s ≤ u/3 := min_le_right _ _
    refine advance (ih hs (min_le_left _ _) (by linarith only [hu,hh])) hb
      (by linarith only [hh]) ?_ hu
    unfold s
    rcases le_total (right F.c k) (u/3) with h|h
    · rwa [min_eq_left h]
    rw [min_eq_right h]
    linarith only [F.pos]

theorem realises (h : Reach F 1) : F.data.E.Nonempty := by
  apply existence.mpr
  refine ⟨endpoints F,?_⟩
  intro j hj _
  obtain ⟨p,m,P,hp,h,ht,hf,h₃,h₄,hJ⟩ := h
  norm_num [Family.data] at hj
  rcases hj with rfl|rfl|rfl
  · exact first F
  · apply accepted (m:=m) 3 F.pos hp F.mid_cut.ge (by rw [F.mid_cut];exact h) ht hf _ hJ
    norm_num [h₃,Family.data,Family.row]
  apply accepted (m:=m) 4 F.pos hp F.end_cut.ge (by rw [F.end_cut];exact h) ht hf _ hJ
  norm_num [h₄,Family.data,Family.row]

end Sumsets.Spectra.Bands
