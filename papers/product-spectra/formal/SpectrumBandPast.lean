module

public import SpectrumBandData

/-! At a middle visit the last height either came from the reset or forces a jump from c/6 to c. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Bands
open Sumsets.Spectra.Many

variable {c t u w : ℝ} {F : Family} {P R : Entry} {m k : ℕ}

@[expose] def left (c : ℝ) (k : ℕ) := c*3^k
@[expose] def right (c : ℝ) (k : ℕ) := c*((13*3^k-3)/8)

theorem left_step : left c (k+1) = 3*left c k := by unfold left; rw [pow_succ];ring
theorem right_step : right c (k+1) = 3*right c k + 3*c/4 := by
  unfold right; rw [pow_succ];ring
theorem right_zero : right c 0 = 5*c/4 := by unfold right;ring
theorem left_zero : left c 0 = c := by simp [left]

theorem first_height {r p : ℝ} (hr : 0 < r) (hp : r ≤ p)
    (h : Chain F.data 0 F.c m (beginAt F.data r p) P) : P.V 1 ≤ P.p := by
  generalize hS : beginAt F.data r p = Z at h
  induction h with
  | nil P₀ =>
    subst P₀
    norm_num [beginAt,Data.M,Family.data]
    linarith
  | snoc _ hs ih =>
    specialize ih hS
    obtain ⟨b,hp',_,hl,_,hb,_,_,_,hu⟩ := hs
    rw [hu 1 (by simp [Family.data]),one_mul]
    rw [F.lambda] at hl
    exact max_le (by linarith) (by linarith)

theorem floor_one (h : P.floors F.data) : 2/3*P.p ≤ P.V 1 := by
  simpa [Family.data,Family.row] using h 1 (by simp [Family.data])

theorem band_past {r p : ℝ} (hr : 0 < r) (hp : r ≤ p) (hc : r ≤ F.c)
    (h : Chain F.data 0 F.c m (beginAt F.data r p) R) (hf : R.floors F.data)
    (hy : R.V 3 ≤ F.c/2) (hz : F.c/3 ≤ R.V 4) :
    ∃ k, left F.c k ≤ R.p ∧ R.p ≤ right F.c k ∧ R.V 1 ≤ 2/3*right F.c k := by
  have ha := floor_one hf
  generalize hS : beginAt F.data r p = Z at h
  induction h with
  | nil P₀ =>
    subst P₀
    refine ⟨0,?_⟩
    rw [left_zero,right_zero]
    norm_num [beginAt,Data.M,Family.data] at hz ha ⊢
    exact ⟨by linarith,by linarith,by linarith⟩
  | @snoc m _ P R chain hs ih =>
    obtain ⟨b,hp',_,hl,hw,hb,hf',_,_,hu⟩ := hs
    rw [F.lambda] at hl
    change b ≤ 6*P.p at hw
    have h₁ := hu 1 (by simp [Family.data])
    rw [one_mul] at h₁
    rw [hu 3 (by simp [Family.data]),max_le_iff] at hy
    rw [hu 4 (by simp [Family.data]),le_max_iff] at hz
    rcases hz with hz|hz
    · obtain ⟨k,hk,hh,he⟩ := ih hf' hy.1 hz (floor_one hf') hS
      refine ⟨k+1,?_⟩
      rw [left_step,right_step]
      have hv : R.V 1 ≤ 2/3*(3*right F.c k+3*F.c/4) := by
        rw [h₁]
        exact max_le (by linarith only [he,hh,hp',F.pos]) (by linarith only [hy.2,hh])
      exact ⟨by linarith only [hk,hl,hb],by linarith only [hv,ha],hv⟩
    rw [← hS] at chain
    have hp₁ := first_height hr hp chain
    have hv : R.V 1 ≤ 5*F.c/6 := by
      rw [h₁]
      exact max_le (by linarith only [hy.2,hz,hp₁,F.pos]) (by linarith only [hw,hy.2,hz])
    refine ⟨0,?_⟩
    rw [left_zero,right_zero]
    exact ⟨by linarith only [hw,hz,hb],by linarith only [hv,ha],by linarith only [hv]⟩

theorem middle (h : F.data.E.Nonempty) : ∃ k, left F.c k ≤ 1 ∧ 1 ≤ right F.c k := by
  have hv := existence.mp h
  have hj : (3:ℝ) ∈ F.data.I := by simp [Family.data]
  have he := hv.2 _ hj (by norm_num [Family.data,Family.row]; exact F.pos)
  rw [Trip,F.mid_cut] at he
  obtain ⟨r,p,B,Q,m,n,hr,hp,hc,hb,hb',hf,hy,_⟩ := he
  have hz := hf 4 (by simp [Family.data])
  rw [hb',mul_one] at hz
  norm_num [Family.data,Family.row] at hz hy
  obtain ⟨k,hl,hu,_⟩ := band_past hr hp hc hb hf hy.le hz
  exact ⟨k,hl.trans_eq hb',hb'.symm.le.trans hu⟩

end Sumsets.Spectra.Bands
