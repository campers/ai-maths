module

public import WindowCount
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section
namespace MaxOrder.Packing
open Finset Real Main

variable {R Z B δ ε a : ℝ} {j p : ℕ}

theorem exp_bounds {x e : ℝ} (hx : |x| ≤ e) (he : e ≤ 1/2) :
    |exp x - 1| ≤ 2*e := by
  have he' := (abs_nonneg x).trans hx
  have hh := exp_bound_div_one_sub_of_interval he' (by linarith)
  have h1 := (div_le_iff₀ (show 0 < 1-e by linarith)).mpr
    (show (1:ℝ) ≤ (1+2*e)*(1-e) by nlinarith)
  rw [abs_le] at hx ⊢
  exact ⟨by linarith [add_one_le_exp x],
    by linarith [exp_le_exp.mpr hx.2]⟩

theorem normalized (s : Scale R Z B δ ε) (h : Center R Z j a)
    (hp : p.Prime) (he : p ≠ 2) (i : Bool) :
    fee i (p,j-1) / B =
      a * exp ((j:ℝ)*(log p-a)-Sieve.offset (mult i) p) := by
  have hp' := cast_ge hp
  have hp0 : (0:ℝ) < p := by linarith
  have ha : 0 < a := by linarith [h.lo,s.log_size,s.hr]
  have hj := h.jlo
  have hw : 0 < 1-1/(p:ℝ) := by rw [sub_pos,div_lt_one hp0]; linarith
  rw [fee_high hp i (by omega) (by simp [he]),Nat.sub_add_cancel (by omega)]
  have hz := s.bpos
  apply Real.strictMonoOn_log.injOn (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
  rw [log_div (by positivity) hz.ne',log_mul (by positivity) (by positivity),log_pow,log_pow,
    s.blog,log_mul ha.ne' (exp_pos _).ne',log_exp,Sieve.offset]
  linarith [h.eq]

theorem window_price (s : Scale R Z B δ ε) (h : Center R Z j a) (hp : p.Prime)
    (hl : |log p-a| ≤ 16*ε) (i : Bool) :
    |fee i (p,j-1)/B - a| ≤ 1/Z ∧ |gain (p,j-1)-a| ≤ 1/Z ∧
    (a+8*ε ≤ log p → B < rate i (p,j-1)) ∧
    (log p ≤ a-8*ε → rate i (p,j-1) < B) := by
  have he := s.epos
  have hb := s.bpos
  have hz := s.zpos
  have hx := size_z s
  have ha : 4 ≤ a := by linarith [h.lo,s.log_size,s.hr]
  have hpl : R^3/32 ≤ log p := by linarith [s.log_size,h.lo,(eps_limits s).1,
    (abs_le.mp hl).1,s.hr]
  have hpl' : 4 ≤ log p := by linarith [hpl,s.log_size,s.hr]
  obtain ⟨hne,ho,ho'⟩ := window_prime s hp hpl i
  let x := (j:ℝ)*(log p-a)-Sieve.offset (mult i) p
  have hnorm : fee i (p,j-1)/B = a*exp x := normalized s h hp hne i
  have hj : (2:ℝ) ≤ j := by exact_mod_cast h.jlo
  have hx1 : |x| ≤ 17*Z*ε := by
    have h1 := abs_sub_le ((j:ℝ)*(log p-a)) 0 (Sieve.offset (mult i) p)
    rw [sub_zero,zero_sub,abs_neg,abs_of_nonneg ho,abs_mul,Nat.abs_cast] at h1
    unfold x
    linarith [mul_le_mul h.jhi hl (abs_nonneg _) hz.le,
      mul_le_mul_of_nonneg_right hx he.le]
  have h2 := exp_bounds hx1 (eps_limits s).2.1
  have h3 := (eps_limits s).2.2
  have hw : 2*ε ≤ Z^2*ε :=
    mul_le_mul_of_nonneg_right (by nlinarith : 2 ≤ Z^2) he.le
  have hu : eligible (p,j-1) := hp
  refine ⟨?_,by change |log p-a| ≤ _; linarith,?_,?_⟩
  · rw [hnorm,← mul_sub_one,abs_mul,abs_of_pos (by linarith : 0 < a)]
    linarith [mul_le_mul h.hi h2 (abs_nonneg _) hz.le]
  · intro hh
    have hk : log p-a < x := by
      unfold x
      nlinarith
    have hv : log p < fee i (p,j-1)/B := by
      rw [hnorm]
      have ht := add_one_le_exp x
      nlinarith
    rw [rate,lt_div_iff₀ (gain_pos hu),mul_comm]
    exact (lt_div_iff₀ hb).mp hv
  intro hh
  have hk : log p-a > x := by
    unfold x
    nlinarith
  have hv : fee i (p,j-1)/B < log p := by
    rw [hnorm,← log_lt_log_iff (by positivity) (by linarith),log_mul (by linarith) (by positivity),
      log_exp]
    have hh' := log_le_sub_one_of_pos (show 0 < a/log p by positivity)
    rw [log_div (by linarith) (by linarith)] at hh'
    have ht : (log a-log (log p)+1)*log p ≤ a := by
      apply (le_div_iff₀ (by linarith : 0 < log p)).mp
      linarith
    nlinarith [log_le_log (by linarith : 0 < log p) (show log p ≤ a by linarith)]
  rw [rate,div_lt_iff₀ (gain_pos hu),mul_comm]
  exact (div_lt_iff₀ hb).mp hv

end MaxOrder.Packing
