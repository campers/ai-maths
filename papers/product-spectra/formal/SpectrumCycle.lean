module

public import SpectrumReturn

/-! Neither the geometric correction nor the run at four can continue forever. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Example

variable {s t u : ℝ} {n : ℕ}

@[expose] def tol (n : ℕ) : ℝ := (1/2:ℝ)^n / 1000

@[expose] def risk : ℕ → ℝ
  | 0 => 9/11
  | n+1 => after (risk n) (select (risk n) (tol n))

@[expose] def jump (n : ℕ) := select (risk n) (tol n)
@[expose] def span (n : ℕ) := length (jump n)

theorem tol_mem (n : ℕ) : tol n ∈ Ioc (0:ℝ) (1/1000) := by
  unfold tol
  exact ⟨by positivity,div_le_div_of_nonneg_right (pow_le_one₀
    (by norm_num) (by norm_num)) (by norm_num)⟩

theorem vanishes : Tendsto tol atTop (𝓝 0) := by
  unfold tol
  simpa only [zero_div] using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)).div_const 1000

theorem risk_mem (n : ℕ) : risk n ∈ Ico (9/11:ℝ) (19/21) := by
  induction n with
  | zero => norm_num [risk]
  | succ n ih => exact next_bounds ih (tol_mem n)

theorem jump_mem (n : ℕ) : jump n ∈ Icc (40/11:ℝ) 4 :=
  (bounds (risk_mem n) (tol_mem n)).1

theorem range_bounds : RangeBounds jump span (40/11) 5 :=
  ⟨by norm_num,fun n => ⟨(jump_mem n).1,limits (jump_mem n)⟩⟩

theorem costs : Costs jump span risk := by
  refine ⟨by norm_num [risk],?_⟩
  intro n
  rw [risk]
  exact div_mul_cancel₀ _ (length_pos (jump_mem n)).ne'

theorem safe (n : ℕ) : 23/99 ≤ rate jump risk n := by
  have h := (bounds (risk_mem n) (tol_mem n)).2
  apply (le_div_iff₀ (show 0 < 1+jump n by linarith only [range_bounds.low n])).mpr
  unfold jump
  linarith only [h]

theorem declines (hn : 83/99 < risk n) :
    9/8*(19/21-risk n) ≤ 19/21-risk (n+1) := by
  have hh : ¬ risk n ≤ 9/11+tol n := by linarith only [hn,(tol_mem n).2]
  rw [risk,select,ite_eq_right hh,ite_eq_right hn.not_ge]
  linarith only [fall hn (risk_mem n).2]

theorem below : ∃ᶠ n in atTop, risk n ≤ 83/99 := by
  intro h
  obtain ⟨k,hk⟩ := eventually_atTop.mp h
  have hg := sub_pos.mpr (risk_mem k).2
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (1/(19/21-risk k))
    (by norm_num : (1:ℝ) < 9/8)
  have hf (j : ℕ) : (9/8:ℝ)^j*(19/21-risk k) ≤ 19/21-risk (k+j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans
        (declines (lt_of_not_ge (hk _ (Nat.le_add_right _ _))))
  linarith only [hf m,(div_lt_iff₀ hg).mp hm,(risk_mem (k+m)).1]

theorem returns : ∃ᶠ n in atTop, risk n ≤ 9/11+tol n := by
  intro h
  obtain ⟨a,ha⟩ := eventually_atTop.1 h
  obtain ⟨k,hk,h₁⟩ := (below.and_eventually (eventually_ge_atTop a)).exists
  have hn (j : ℕ) : ¬risk (k+j) ≤ 9/11+tol (k+j) :=
    ha _ (h₁.trans (Nat.le_add_right _ _))
  have hf (j : ℕ) :
      risk (k+j) ≤ 83/99 ∧ risk (k+j)-9/11 = (3/14:ℝ)^j*(risk k-9/11) := by
    induction j with
    | zero => simpa using hk
    | succ j ih =>
      rw [← Nat.add_assoc,risk,select,ite_eq_right (hn j),ite_eq_left ih.1,four_step,pow_succ']
      exact ⟨by linarith only [ih.1],by linarith only [ih.2]⟩
  obtain ⟨m,hm⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : 0 ≤ (3/7:ℝ)) (by norm_num)).eventually
    (eventually_lt_nhds (tol_mem k).1)).exists
  apply hn m
  rw [show risk (k+m) ≤ 9/11 + tol (k+m) ↔ risk (k+m)-9/11 ≤ tol (k+m) by constructor <;> intro <;> linarith,
    (hf m).2,show (3/14:ℝ) = (1/2)*(3/7) by norm_num,mul_pow,mul_assoc,
    show tol (k+m) = (1/2:ℝ)^m * tol k by rw [tol,tol,pow_add]; ring]
  exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (by positivity)
    (show risk k-9/11 ≤ 1 by linarith only [hk])).trans hm.le) (by positivity)

theorem four : ∃ᶠ n in atTop, jump n = 4 := by
  apply frequently_atTop.mpr
  intro k
  obtain ⟨n,hn,hv⟩ := frequently_atTop.mp returns (k+1)
  cases n with
  | zero => omega
  | succ n =>
    refine ⟨n,by omega,preceding (risk_mem _) (tol_mem _) ?_⟩
    exact le_trans hv (add_le_add_right (tol_mem _).2 _)

end Sumsets.Spectra.Example
