module

public import PowerBand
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

open Chebyshev

/-- R = log Z and B = exp Z. The two auxiliary prices are
δ = 1/R for each power sum, and ε = exp(-4R) for the PNT. -/
structure Scale (R Z B δ ε : ℝ) : Prop where
  hr : 100 ≤ R
  hz : Z = exp R
  hb : B = exp Z
  hd : δ * R = 1
  he : ε = exp (-4*R)
  pnt : ∀ t : ℝ, 0 < t → R^3/32 ≤ log t → |theta t - t| ≤ ε*t

namespace Scale
variable {R Z B δ ε : ℝ}

theorem zpos (s : Scale R Z B δ ε) : 0 < Z := s.hz.symm ▸ exp_pos R
theorem bpos (s : Scale R Z B δ ε) : 0 < B := s.hb.symm ▸ exp_pos Z
theorem epos (s : Scale R Z B δ ε) : 0 < ε := s.he.symm ▸ exp_pos _
theorem rpos (s : Scale R Z B δ ε) : 0 < R := by linarith [s.hr]

theorem dpos (s : Scale R Z B δ ε) : 0 < δ := by
  have h : 0 < δ*R := s.hd ▸ zero_lt_one
  exact pos_of_mul_pos_left h s.rpos.le

theorem dtiny (s : Scale R Z B δ ε) : δ ≤ 1/10 := by
  nlinarith [s.hr,s.hd,s.dpos]

theorem dvalue (s : Scale R Z B δ ε) : δ = 1/R := by
  rw [eq_div_iff s.rpos.ne', s.hd]

theorem zlarge (s : Scale R Z B δ ε) : R^3 ≤ Z := by
  have h := pow_div_factorial_le_exp R s.rpos.le 4
  norm_num [Nat.factorial] at h
  rw [s.hz]
  linarith [mul_le_mul_of_nonneg_right s.hr (pow_nonneg s.rpos.le 3),
    pow_nonneg s.rpos.le 3]

theorem dz (s : Scale R Z B δ ε) : 4*R ≤ δ*Z := by
  rw [s.dvalue, one_div, inv_mul_eq_div, le_div_iff₀ s.rpos]
  linarith [s.zlarge, mul_le_mul_of_nonneg_right s.hr (sq_nonneg R), sq_nonneg R]

theorem zsize (s : Scale R Z B δ ε) : 100*R ≤ Z := by
  have h : 100 ≤ R^2 := by nlinarith [s.hr]
  linarith [mul_le_mul_of_nonneg_right h s.rpos.le,s.zlarge]

theorem zlog (s : Scale R Z B δ ε) : log Z = R := by rw [s.hz,log_exp]
theorem blog (s : Scale R Z B δ ε) : log B = Z := by rw [s.hb,log_exp]

theorem esize (s : Scale R Z B δ ε) : 8*ε*Z ≤ δ := by
  rw [s.dvalue, le_div_iff₀ s.rpos, s.he, s.hz, mul_assoc (8:ℝ), ← exp_add,
    show -4*R+R = -(3*R) by ring, exp_neg, ← div_eq_mul_inv, div_mul_eq_mul_div,
    div_le_iff₀ (exp_pos _)]
  have h := pow_div_factorial_le_exp (3*R) (by linarith [s.hr]) 2
  norm_num [Nat.factorial] at h
  nlinarith [s.hr]

theorem log_size (s : Scale R Z B δ ε) : 100*R ≤ R^3/32 := by
  have he : 3200 ≤ R^2 := by nlinarith [s.hr]
  linarith [mul_le_mul_of_nonneg_right he s.rpos.le]

theorem upper_log (s : Scale R Z B δ ε) {p j r : ℕ} (hp : p.Prime) (hr : r ≤ 2)
    (hx : log p ≤ 2*Z) (hj : 1 ≤ j)
    (hlev : j ≤ ⌊Sieve.level Z r p⌋₊) :
    (j:ℝ)*log p ≤ Z + 2*R := by
  have hl : 0 < log p := log_pos (by exact_mod_cast hp.one_lt)
  have hz := s.zpos
  have hu := log_le_log hl hx
  rw [log_mul (by norm_num) hz.ne',s.zlog] at hu
  have hh := (Sieve.offset_any hr hp).2
  have h4 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
  have h1 : 0 < ⌊Sieve.level Z r p⌋₊ := hj.trans hlev
  have hp' := Nat.pos_of_floor_pos h1
  have h := (Nat.le_floor_iff hp'.le).mp hlev
  unfold Sieve.level at h
  rw [le_div_iff₀ hl] at h
  linarith [Sieve.log_two_bounds.2,s.hr]

theorem log_offset (s : Scale R Z B δ ε) {p r : ℕ} (hr : r ≤ 2)
    (hx : R^3/32 ≤ log p) :
    Sieve.offset r p ≤ log (1+δ) := by
  have hd := s.dpos
  have hp : (0:ℝ) < p := by
    by_contra! h
    have h0 := le_antisymm h (Nat.cast_nonneg (α := ℝ) p)
    rw [h0,log_zero] at hx
    linarith [s.log_size,s.hr]
  have hu : 8*R ≤ (p:ℝ) := by linarith [log_le_sub_one_of_pos hp,s.log_size,s.hr]
  have he : 1/(p:ℝ) ≤ δ/8 := by
    rw [s.dvalue, show (1:ℝ)/R/8 = 1/(R*8) by ring]
    rw [div_le_div_iff₀ hp (mul_pos s.rpos (by norm_num))]
    linarith
  have ha : 0 < 1 - 1/(p:ℝ) := by linarith [s.dtiny]
  have h1 : 0 ≤ -log (1-1/(p:ℝ)) := by
    linarith [log_le_sub_one_of_pos ha,show 0 ≤ 1/(p:ℝ) by positivity]
  have h2 : 1 ≤ (1+δ)*(1-1/(p:ℝ))^2 := by
    calc
      _ ≤ (1+δ)*(1-δ/4) := by nlinarith [s.dtiny]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith [sq_nonneg (1/(p:ℝ))]
  have he' := log_nonneg h2
  rw [log_mul (by positivity) (by positivity), log_pow] at he'
  push_cast at he'
  have hr' : (r:ℝ) ≤ 2 := by exact_mod_cast hr
  unfold Sieve.offset
  linarith [mul_le_mul_of_nonneg_right hr' h1]

end Scale
end MaxOrder.Main
