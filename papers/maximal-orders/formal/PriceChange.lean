module

public import NicolasTotal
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

/-- X = log x, B = (x-c)/X, Z = log B. -/
structure Price (x X B Z c : ℝ) : Prop where
  hx : 0 < x
  hX : X = log x
  h100 : 100 ≤ X
  hc : 0 ≤ c
  hc' : c ≤ 1
  eqB : B = (x-c)/X
  eqZ : Z = log B

namespace Price

variable {x X B Z c : ℝ}

theorem big (h : Price x X B Z c) : 100 ≤ x := by
  linarith [h.hX,h.h100,log_le_sub_one_of_pos h.hx]

theorem xpos (h : Price x X B Z c) : 0 < X := by linarith [h.h100]

theorem bpos (h : Price x X B Z c) : 0 < B := by
  rw [h.eqB]
  exact div_pos (by linarith [h.hc',h.big]) h.xpos

theorem discount (h : Price x X B Z c) : x/2 ≤ B*X ∧ B*X ≤ x := by
  rw [h.eqB,div_mul_cancel₀ _ h.xpos.ne']
  constructor <;> linarith [h.hc,h.hc',h.big]

theorem fits (h : Price x X B Z c) : B ≤ x :=
  (le_mul_of_one_le_right h.bpos.le (by linarith [h.h100] : 1 ≤ X)).trans h.discount.2

theorem upper (h : Price x X B Z c) : Z ≤ X := by
  rw [h.eqZ,h.hX]
  exact log_le_log h.bpos h.fits

theorem half (h : Price x X B Z c) : X ≤ 2*Z := by
  have hp := h.xpos
  have ht := log_le_log (half_pos h.hx) h.discount.1
  rw [log_div h.hx.ne' (by norm_num), log_mul h.bpos.ne' hp.ne',← h.hX,← h.eqZ] at ht
  have hh := log_le_sub_one_of_pos (by positivity : 0 < X/4)
  rw [log_div hp.ne' (by norm_num),show (4:ℝ) = 2*2 by norm_num,
    log_mul (by norm_num) (by norm_num)] at hh
  linarith [h.h100,Sieve.log_two_bounds.2]

theorem fits_top (h : Price x X B Z c) : x ≤ 4*B*Z := by
  linarith [h.discount.1,mul_le_mul_of_nonneg_left h.half h.bpos.le]

theorem logarithms (h : Price x X B Z c) : log Z ≤ log X ∧ log X ≤ log Z + 1 := by
  have hz : 0 < Z := by linarith [h.half,h.h100]
  have hh := log_le_log h.xpos h.half
  rw [log_mul (by norm_num) hz.ne'] at hh
  exact ⟨log_le_log hz h.upper,by linarith [Sieve.log_two_bounds.2]⟩

theorem one_level (h : Price x X B Z c) {p r : ℕ} (hp : p.Prime) (hu : (p:ℝ) ≤ x)
    (hr : 1 ≤ r) (hr' : r ≤ 2) : 1 ≤ Sieve.level Z r p := by
  have hl : 0 < log p := log_pos (by exact_mod_cast hp.one_lt)
  rcases le_or_gt (log p) 1 with h1|h1
  · exact Sieve.level_any hr' hp (by linarith [h.h100,h.half])
  have ht := log_le_log (lt_trans zero_lt_one (by exact_mod_cast hp.one_lt : (1:ℝ) < p)) hu
  rw [← h.hX] at ht
  have hm := log_le_sub_one_of_pos (div_pos h.xpos hl)
  rw [log_div h.xpos.ne' hl.ne'] at hm
  have hv : X/log p ≤ X-log p+1 := by
    rw [div_le_iff₀ hl]
    nlinarith
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have he : 1 - 1 / (p:ℝ) ≤ 1 - c/x := by
    have hf : c/x ≤ 1/(p:ℝ) := by
      have hm := h.hc
      have hp0 : (0:ℝ) < p := by linarith
      gcongr
      exact h.hc'
    linarith
  have hh : 0 < 1-1/(p:ℝ) := sub_pos.mpr ((div_lt_one (by linarith : (0:ℝ)<p)).mpr hp1)
  have ha : log (1-c/x) = Z + log X - X := by
    have heq : 1-c/x = B*X/x := by
      rw [h.eqB,div_mul_cancel₀ _ h.xpos.ne',sub_div,div_self h.hx.ne']
    rw [heq, log_div (mul_pos h.bpos h.xpos).ne' h.hx.ne', log_mul h.bpos.ne'
      h.xpos.ne',← h.eqZ, ← h.hX]
  have hh' := log_le_log hh he
  have ht' := log_le_sub_one_of_pos hh
  have hn : 0 ≤ -log (1-1/(p:ℝ)) := by linarith [show 0 ≤ 1/(p:ℝ) by positivity]
  have hr0 : (1:ℝ) ≤ r := by exact_mod_cast hr
  unfold Sieve.level Sieve.offset
  rw [one_le_div hl]
  linarith [mul_le_mul_of_nonneg_right hr0 hn]

end Price
end MaxOrder.Main
