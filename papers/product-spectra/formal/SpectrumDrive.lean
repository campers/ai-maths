module

public import SpectrumDriveQuestion

/-! Taking the full first ratio recovers Lemma 7. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Three
open Sumsets.Spectra.Many Family

variable {F : Family} {d c θ : ℝ} {n k : ℕ}


theorem S_step (F : Family) (d θ : ℝ) (k : ℕ) :
    F.S d θ (k+1) = F.a+(F.S d θ k+F.x-1)/F.len (F.T d θ k) := by
  rw [S]; rfl

theorem T_start (F : Family) (d θ : ℝ) : F.T d θ 0 = F.headRatio d θ := by simp [T]
theorem T_pos_index (h : 0 < k) : F.T d θ k = (2-F.S d θ k)/d-1 := by
  simp [T,h.ne']

theorem head_full (F : Family) (d : ℝ) : F.headRatio d 1 = F.t d 0 := by
  simp only [headRatio,one_mul,add_sub_cancel]

theorem full_ratio (F : Family) (d : ℝ) (k : ℕ) : F.T d 1 k = (2-F.S d 1 k)/d-1 := by
  cases k with
  | zero => rw [T_start,head_full,t,S,s]
  | succ j => exact T_pos_index (by omega)

theorem full_s (F : Family) (d : ℝ) (n : ℕ) : F.S d 1 n = F.s d n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [S_step,full_ratio,ih,s]

theorem full_t (F : Family) (d : ℝ) (n : ℕ) : F.T d 1 n = F.t d n := by
  rw [full_ratio,full_s,t]

theorem full_p (F : Family) (d : ℝ) (n : ℕ) : F.Q d 1 n = F.P d n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [Q,full_t,ih,P]

theorem Window.drive (H : Window F d c n) : Drive F d c 1 n := by
  refine ⟨H.family,H.index,⟨zero_lt_one,le_rfl⟩,H.lo,H.hi,?_,?_,?_,?_,?_,?_⟩
  all_goals simp only [factor,ite_true,full_t,full_p,endRatio,full_s]
  · exact H.beyond
  · exact H.within
  · exact H.value_c
  · exact H.start
  · exact H.stop
  exact H.room

end Sumsets.Spectra.Three
