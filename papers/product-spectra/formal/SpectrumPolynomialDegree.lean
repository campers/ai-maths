module

public import SpectrumColumnTop

/-! The eliminant has degree exactly 2n on both branches, even at index one. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {a b r c : ℚ} {n k : ℕ}

open Polynomial Sumsets.Spectra.AllDegrees

theorem eq_top (a b r c : ℚ) (k : ℕ) :
    Top (equation a b r c (k+1)) (2*(k+1))
      ((4*c*(a+b)-2*(if k = 0 then b-a+r else a+b))*(a+b)) := by
  have h := shifted_top a b r k
  have g := (column_top a b k).1
  have hx : Top (X : ℚ[X]) 1 1 := by constructor <;> simp
  have h₁ := (prod_top (prod_top ((const_top 15 one_pos).sub hx) h) h).up
  have h₂ := prod_top (prod_top ((line_top (-3+2*c)).scale 2) h) g
  have h₃ := prod_top (g.scale (4*c)) g
  rw [show 1+k+k+1 = 2*(k+1) by omega] at h₁
  rw [show 1+k+(k+1) = 2*(k+1) by omega] at h₂
  rw [show k+1+(k+1) = 2*(k+1) by omega] at h₃
  unfold equation
  convert (h₁.sub h₂).add h₃ using 1
  ring

theorem degree_eq (hn : 1 ≤ n) (hc : c ∈ Ioc (0:ℚ) (1/1856))
    (hb : branches a b r c n) : (equation a b r c n).natDegree = 2*n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  apply (eq_top a b r c k).exact_degree
  rcases hb with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · apply mul_ne_zero _ (by norm_num)
    split <;> linarith only [hc.2]
  apply mul_ne_zero _ (by norm_num)
  have hr : 0 < shift c (k+1) := by
    have hp := hc.1
    unfold shift
    positivity
  split <;> linarith only [hc.2,hr]

end Sumsets.Spectra.IntegerFamily
