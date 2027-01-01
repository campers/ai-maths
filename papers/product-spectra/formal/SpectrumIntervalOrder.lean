module

public import SpectrumIntervalQuestion
public import SpectrumPowerLaw

/-! Monotonicity and continuity give a unique parameter for each prescribed time ratio. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Intervals
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {N M A B d e c b x y t a : ℝ} {i j n m : ℕ}

/-- With the same maximal first jump, increasing the rate reduces the elapsed time. -/
theorem elapsed_le (hc : c ∈ rangeC) (hb : b ∈ rangeC) (hn : 1 ≤ n) (hle : c ≤ b) :
    elapsed n 1 c ≤ elapsed n 1 b := by
  have h := standard hc hn
  have g := standard hb hn
  rcases (h.order g hle le_rfl).eq_or_lt with he|he
  · rw [elapsed,elapsed,he]
  have hq (j : ℕ) : second.Q (delta n 1 c) 1 j ≤ second.Q (delta n 1 b) 1 j := by
    induction j with
    | zero => simp [Q]
    | succ j ih =>
      have ht := (compared g.rate h.rate full_param full_param he le_rfl j).2
      rw [Q,Q]
      exact mul_le_mul ih (by rw [len_eq,len_eq];linarith only [ht])
        (lp h.rate full_param j).le (qp g.rate full_param j).le
  exact hq n

@[expose] def errorAt (n : ℕ) (a N : ℝ) := qOf N - a*elapsed n 1 (cOf N)

theorem error_strict (hn : 1 ≤ n) (ha : 0 ≤ b) : StrictMonoOn (errorAt n b) (Ici 66822) := by
  intro x hx y hy h
  have hc : cOf y < cOf x :=
    div_lt_div_of_pos_left (by norm_num) (by linarith only [show (66822:ℝ) ≤ x from hx])
      (sub_lt_sub_right h _)
  have ht := mul_le_mul_of_nonneg_left (elapsed_le (large hy).1 (large hx).1 hn hc.le) ha
  unfold errorAt qOf
  linarith only [h,ht]

theorem error_cont (hn : 1 ≤ n) (b : ℝ) : ContinuousOn (errorAt n b) (Ici 66822) := by
  have hc : ContinuousOn cOf (Ici 66822) := by
    unfold cOf
    apply continuousOn_const.div (continuousOn_id.sub continuousOn_const)
    intro N h
    change N-6 ≠ 0
    linarith only [show 66822 ≤ N from h]
  exact (show ContinuousOn qOf (Ici 66822) by unfold qOf;fun_prop).sub
    (continuousOn_const.mul (cont_elapsed hc (continuousOn_const (c:=(1:ℝ)))
      (fun _ h => (large h).1) (fun _ _ => full_param) hn (fun _ _ => Or.inr rfl)))

theorem error_start (hn : 2 ≤ n) (hb : 1 ≤ b) : errorAt n b 66822 < 0 := by
  have h := standard (large (show (66822:ℝ) ≤ 66822 from le_rfl)).1 (n:=n) (by omega)
  have hp : (8:ℝ) < elapsed n 1 (cOf 66822) :=
    (show 8 < second.ell^2 by rw [ell_value];norm_num).trans_le
      ((pow_le_pow_right₀ ell_gt.le hn).trans (time_lower h.rate full_param _))
  rw [errorAt,sub_neg,qOf]
  exact (show (66822-6:ℝ)/8352=8 by norm_num).trans_lt
    (hp.trans_le (le_mul_of_one_le_left (by linarith only [hp]) hb))

theorem error_zero (hn : 2 ≤ n) (hb : 1 ≤ b) :
    ∃ N : ℝ, 66822 ≤ N ∧ errorAt n b N = 0 := by
  let M := 6 + 8352*(b*elapsed n 1 (cOf 66822))
  have h := error_start hn hb
  unfold errorAt qOf at h
  have hM : 66822 ≤ M := by unfold M;linarith only [h]
  have hc : cOf M ≤ cOf 66822 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (sub_le_sub_right hM _)
  have hp := mul_le_mul_of_nonneg_left
    (elapsed_le (large hM).1 (large le_rfl).1 (by omega : 1 ≤ n) hc) (by linarith only [hb] : 0 ≤ b)
  have hg : 0 ≤ errorAt n b M := by
    unfold errorAt qOf
    rw [show (M-6)/8352=b*elapsed n 1 (cOf 66822) by dsimp [M];ring]
    exact sub_nonneg.mpr hp
  obtain ⟨N,hN,he⟩ := intermediate_value_Icc hM
    ((error_cont (by omega : 1 ≤ n) b).mono Icc_subset_Ici_self) ⟨h.le,hg⟩
  exact ⟨N,hN.1,he⟩

end Sumsets.Spectra.IntegerFamily.Intervals
