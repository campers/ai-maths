module

public import SpectrumCrossStrict

/-! Strict increase across all changes of index, by comparing the two elapsed times directly. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {d e θ φ c b N : ℝ} {n j : ℕ}


theorem time_comparison (H : Drive second d c θ n) (G : Drive second e b φ j)
    (h : d ≤ e) (k m : ℕ) (hs : second.S e φ m < second.S d θ k) :
    second.factor θ * second.Q d θ k < second.Q e φ m ∧
    second.factor θ * weighted d θ k < weighted e φ m := by
  induction k generalizing m with
  | zero =>
    cases m with
    | zero => exact (lt_irrefl _ hs).elim
    | succ m =>
      unfold weighted
      rw [← mul_assoc]
      apply inflate G (H.sa _) hs
      have hb : second.factor θ ≤ second.ell := by
        unfold factor
        split
        · exact le_rfl
        exact H.ell_ge.le
      rw [Q,S,mul_one,mul_comm]
      apply le_trans (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr H.σp.le))
      rw [H.station]
      exact le_trans (by norm_num [second]) (root_bound G m)
  | succ k ih =>
    cases m with
    | zero => exact (hs.not_ge (H.drop _).2.1).elim
    | succ m =>
      unfold weighted
      rw [← mul_assoc]
      apply inflate G (H.sa _) hs
      rw [mul_assoc,spent H]
      by_cases full : 0 < k ∨ θ = 1
      · exact (ih m (retreat H G h full hs)).2.le
      push Not at full
      rw [show k = 0 by omega,factor,ite_eq_right full.2,weighted,Q,S,one_mul,one_mul]
      exact root_bound G m

theorem strict : StrictMonoOn dim (Ici 66822) := by
  intro A ha B hb h
  by_contra! hh
  obtain ⟨n,θ,H⟩ := selected hb
  obtain ⟨j,φ,G⟩ := selected ha
  have hc : cOf B < cOf A :=
    div_lt_div_of_pos_left (by norm_num) (by linarith only [show (66822:ℝ) ≤ A from ha])
      (sub_lt_sub_right h _)
  have hs := (drive_cross H (large hb).1).cost_strict (drive_cross G (large ha).1) hc hh
  have ht := (time_comparison H G hh n j hs).1
  have he := H.stop.trans_lt (ht.trans_le G.start)
  rw [(large hb).2.2,(large ha).2.2,qOf,qOf] at he
  linarith only [he,h]

end Sumsets.Spectra.IntegerFamily
