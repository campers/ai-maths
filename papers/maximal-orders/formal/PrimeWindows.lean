module

public import PrimeScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section
namespace MaxOrder.Main
open Finset Real

/-- The variable V is Z/j. -/
structure Strip (R Z B δ ε V : ℝ) (j : ℕ) : Prop extends Scale R Z B δ ε where
  hj : 2 ≤ j
  hV : R^3/16 ≤ V
  eqV : (j:ℝ)*V = Z

/-- The lower and upper cutoffs on an exponent slice. -/
def leftCut (Z R : ℝ) (j : ℕ) := exp ((Z-4*R)/j)
def rightCut (q B V : ℝ) (j : ℕ) := exp (log (q*B*V)/j)

namespace Strip

variable {R Z B δ ε V q : ℝ} {j : ℕ}

theorem jtwo (h : Strip R Z B δ ε V j) : (2:ℝ) ≤ j := by exact_mod_cast h.hj
theorem jpos (h : Strip R Z B δ ε V j) : (0:ℝ) < j := by linarith [h.jtwo]
theorem vlarge (h : Strip R Z B δ ε V j) : 100*R ≤ V :=
  (le_trans h.toScale.log_size (by linarith [h.hV,h.hr,h.toScale.log_size]))
theorem vone (h : Strip R Z B δ ε V j) : 1 ≤ V := by linarith [h.vlarge,h.hr]
theorem vpos (h : Strip R Z B δ ε V j) : 0 < V := zero_lt_one.trans_le h.vone
theorem vsize (h : Strip R Z B δ ε V j) : V ≤ Z := by nlinarith [h.eqV,h.jtwo,h.vpos]
theorem jsize (h : Strip R Z B δ ε V j) : (j:ℝ) ≤ Z := by nlinarith [h.eqV,h.jpos,h.vone]

theorem left_eq (h : Strip R Z B δ ε V j) :
    (j:ℝ)*log (leftCut Z R j) = Z-4*R := by
  rw [leftCut, log_exp, mul_div_cancel₀ _ h.jpos.ne']

theorem left_power (h : Strip R Z B δ ε V j) : leftCut Z R j ^ j = ε*B := by
  rw [leftCut, ← exp_natCast_mul, mul_div_cancel₀ _ h.jpos.ne', h.he, h.hb, ← exp_add]
  congr 1
  ring

theorem left_log (h : Strip R Z B δ ε V j) :
    (1-δ)*V ≤ log (leftCut Z R j) := by
  apply le_of_mul_le_mul_left _ h.jpos
  rw [h.left_eq, mul_left_comm, h.eqV]
  linarith [h.toScale.dz]

theorem left_size (h : Strip R Z B δ ε V j) : R^3/32 ≤ log (leftCut Z R j) := by
  refine le_trans ?_ h.left_log
  nlinarith [h.hV,h.vpos,h.toScale.dtiny]

theorem right_eq (h : Strip R Z B δ ε V j) (hq : 0 < q) :
    (j:ℝ)*log (rightCut q B V j) = log q + Z + log V := by
  have hv := h.vpos
  have hb := h.toScale.bpos
  rw [rightCut, log_exp, mul_div_cancel₀ _ h.jpos.ne', log_mul (by positivity) hv.ne',
    log_mul hq.ne' hb.ne', h.toScale.blog]

theorem right_power (h : Strip R Z B δ ε V j) (hq : 0 < q) :
    rightCut q B V j ^ j = q*B*V := by
  have hv := h.vpos
  have hb := h.toScale.bpos
  rw [rightCut, ← exp_natCast_mul, mul_div_cancel₀ _ h.jpos.ne', exp_log (by positivity)]

theorem right_log (h : Strip R Z B δ ε V j) (hq : 0 < q) (hq' : q ≤ 2) :
    log (rightCut q B V j) ≤ (1+δ)*V := by
  have hv := log_le_log h.vpos h.vsize
  rw [h.toScale.zlog] at hv
  apply le_of_mul_le_mul_left _ h.jpos
  rw [h.right_eq hq, mul_left_comm, h.eqV]
  linarith [h.toScale.dz,h.hr,log_le_sub_one_of_pos hq]

theorem within (h : Strip R Z B δ ε V j) (hq : 0 < q) (hq' : q ≤ 2) :
    log (rightCut q B V j) ≤ Z := by
  refine (h.right_log hq hq').trans ?_
  nlinarith [h.toScale.dtiny,h.eqV,h.jtwo,h.vpos]

theorem ordered (h : Strip R Z B δ ε V j) (hq : 1/2 ≤ q) :
    leftCut Z R j ≤ rightCut q B V j := by
  rw [← log_le_log_iff (by unfold leftCut; positivity) (by unfold rightCut; positivity)]
  apply le_of_mul_le_mul_left _ h.jpos
  rw [h.left_eq, h.right_eq (by linarith)]
  have hq0 := log_le_log (by norm_num : (0:ℝ)<1/2) hq
  rw [one_div,log_inv] at hq0
  linarith [log_nonneg h.vone,h.hr,Sieve.log_two_bounds.2]

theorem band (h : Strip R Z B δ ε V j) (hq : 1/2 ≤ q) (hq' : q ≤ 2) :
    Band j (leftCut Z R j) (rightCut q B V j) V B ε δ q := by
  have h0 : 0 < q := by linarith
  have s := h.toScale
  refine ⟨h.hj,exp_pos _,h.ordered hq,h.vone,s.bpos,s.epos.le,s.dpos,s.dtiny,hq',
    ?_,h.left_power.le,h.right_power h0,h.left_log,h.right_log h0 hq',?_⟩
  · exact (mul_le_mul_of_nonneg_left h.jsize (mul_nonneg (by norm_num) s.epos.le)).trans s.esize
  · intro t ht
    exact s.pnt t ((exp_pos _).trans_le ht.1) (h.left_size.trans (log_le_log (exp_pos _) ht.1))

end Strip
end MaxOrder.Main
