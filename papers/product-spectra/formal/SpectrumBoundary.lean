module

public import SpectrumDelta

/-! At zero fraction the first step is stationary. The elapsed time then differs by exactly the factor ell. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {d e θ φ c b N : ℝ} {n j : ℕ}


theorem at_zero : second.T d 0 0 = second.u := by rw [T_start,headRatio,zero_mul,add_zero]

theorem zero_shift (d : ℝ) (n : ℕ) :
    second.S d 0 (n+1) = second.S d 1 n ∧
    second.T d 0 (n+1) = second.T d 1 n ∧
    second.Q d 0 (n+1) = second.ell * second.Q d 1 n := by
  induction n with
  | zero =>
    have hs : second.S d 0 1 = second.S d 1 0 := by
      rw [cost_step,at_zero,S,S]
      norm_num [second]
    refine ⟨hs,?_,?_⟩
    · rw [T_pos_index (by decide : 0 < 1),hs,full_ratio]
    simp only [Q,at_zero,one_mul,mul_one,ell]
  | succ k ih =>
    have hs : second.S d 0 (k+1+1) = second.S d 1 (k+1) := by
      rw [cost_step,ih.1,ih.2.1,cost_step]
    refine ⟨hs,?_,?_⟩
    · rw [T_pos_index (by omega : 0 < k+1+1),hs,full_ratio]
    rw [Q,ih.2.1,ih.2.2,Q,mul_assoc]

theorem delta_zero (hc : c ∈ rangeC) (hn : 1 ≤ n) : delta (n+1) 0 c = delta n 1 c := by
  have h := standard hc hn
  apply Cross.delta_eq
  refine ⟨hc,h.rate,zero_param,by omega,?_⟩
  rw [residual,endRatio,(zero_shift _ _).1,(zero_shift _ _).2.1]
  exact h.root

theorem elapsed_zero (hc : c ∈ rangeC) (hn : 1 ≤ n) :
    elapsed (n+1) 0 c = second.ell * elapsed n 1 c := by
  rw [elapsed,delta_zero hc hn,(zero_shift _ _).2.2,elapsed]

theorem first_short (hc : c ∈ rangeC) : elapsed 1 1 c < 8 := by
  have hh := (standard hc (n:=1) le_rfl).lo (Or.inr rfl)
  have ht : second.t (delta 1 1 c) 0 < 5 := by
    rw [t,Family.s,sub_lt_iff_lt_add,div_lt_iff₀ (dp (standard hc (n:=1) le_rfl).rate)]
    exact lt_of_eq_of_lt (by norm_num [second,low] : 2-second.σ = (5+1)*second.low)
      (mul_lt_mul_of_pos_left hh (by norm_num))
  rw [elapsed,Q,Q,one_mul,len_eq,full_t]
  linarith only [ht]

theorem bracket (hc : c ∈ rangeC) {q : ℝ} (hq : 8 ≤ q) :
    ∃ n : ℕ, 1 ≤ n ∧ elapsed n 1 c ≤ q ∧ q < elapsed (n+1) 1 c := by
  have h : ∃ m : ℕ, q < elapsed (m+1) 1 c := by
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt q
      (show 1 < second.ell by rw [ell_value]; norm_num)
    exact ⟨k,hk.trans_le ((pow_le_pow_right₀ (by rw [ell_value]; norm_num)
      (Nat.le_succ k)).trans (time_lower (standard hc (by omega : 1 ≤ k+1)).rate full_param _))⟩
  classical
  have hx : ∃ k : ℕ, q < elapsed (k+1) 1 c ∧ ∀ j < k, ¬ q < elapsed (j+1) 1 c :=
    ⟨Nat.find h,Nat.find_spec h,fun _ hlt => Nat.find_min h hlt⟩
  obtain ⟨k,hk,hmin⟩ := hx
  cases k with
  | zero => exact ((first_short hc).le.trans hq |>.not_gt hk).elim
  | succ k => exact ⟨k+1,by omega,le_of_not_gt (hmin k (Nat.lt_succ_self _)),hk⟩

end Sumsets.Spectra.IntegerFamily
