module

public import AdjacentLevels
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

open Chebyshev

variable {R Z B δ ε : ℝ}

theorem size_z (s : Scale R Z B δ ε) : 10000 ≤ Z := by linarith [s.zsize,s.hr]

theorem eps_scale (s : Scale R Z B δ ε) : ε * Z^4 = 1 := by
  rw [s.he,s.hz, ← exp_natCast_mul,← exp_add]
  norm_num

theorem eps_limits (s : Scale R Z B δ ε) :
    16*ε ≤ 1 ∧ 17*Z*ε ≤ 1/2 ∧ 34*Z^2*ε ≤ 1/Z := by
  have hz := size_z s
  have hz' := s.zpos
  have h1 : 34*ε*Z^3 ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_left (show 34 ≤ Z by linarith)
      (show 0 ≤ ε*Z^3 from mul_nonneg s.epos.le (by positivity)),eps_scale s]
  have h2 : Z ≤ Z^3 := by nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ Z^2 by nlinarith) hz'.le]
  have h3 := mul_le_mul_of_nonneg_left h2 s.epos.le
  rw [le_div_iff₀ hz']
  exact ⟨by nlinarith [s.epos],by linarith,by linarith⟩

theorem window_count (s : Scale R Z B δ ε) {a b : ℝ}
    (ha : R^3/32 ≤ a) (hb : b ≤ 2*Z) (hab : a+8*ε ≤ b) :
    16*Z ≤ ((primes (exp a) (exp b)).card:ℝ) := by
  have he := s.epos
  have he' := (eps_limits s).1
  have hh := s.log_size.trans ha
  have h := s.pnt (exp a) (exp_pos _) (by rwa [log_exp])
  have h' := s.pnt (exp b) (exp_pos _) (by rw [log_exp]; linarith)
  have hu := (abs_le.mp h).2
  have hl := (abs_le.mp h').1
  have hpos := exp_pos a
  have hg : exp a * (1+8*ε) ≤ exp b := by
    refine le_trans (b := exp (a+8*ε)) ?_ (exp_le_exp.mpr hab)
    rw [exp_add]
    exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (8*ε)]) hpos.le
  have hm : ε * exp a ≤ theta (exp b)-theta (exp a) := by
    have ht := mul_le_mul_of_nonneg_left hg (show 0 ≤ 1-ε by linarith)
    have h3 := mul_le_mul_of_nonneg_right (show 8*ε ≤ 1 by linarith)
      (mul_pos he hpos).le
    linarith [mul_pos he hpos]
  have h4 : Z^3 ≤ ε * exp a := by
    rw [s.he,s.hz,← exp_natCast_mul,← exp_add,exp_le_exp]
    push_cast
    linarith [s.hr]
  have h5 : exp a ≤ exp b := exp_le_exp.mpr (by linarith)
  have h6 := weighted_abel (k := 0) hpos.le h5
  simp [weighted] at h6
  have h7 : theta (exp b)-theta (exp a) ≤
      ((primes (exp a) (exp b)).card:ℝ)*(2*Z) := by
    rw [← h6, ← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro p hp
    obtain ⟨hp1,hp2,_⟩ := (primes_mem hpos.le h5).mp hp
    exact (log_le_log (hpos.trans hp1) hp2).trans (by rwa [log_exp])
  have hz := s.zpos
  apply le_of_mul_le_mul_right _ (show 0 < 2*Z by positivity)
  refine le_trans ?_ (h4.trans (hm.trans h7))
  linarith [mul_le_mul_of_nonneg_right (size_z s) (sq_nonneg Z),sq_nonneg Z]

theorem window_prime (s : Scale R Z B δ ε) {p : ℕ} (hp : p.Prime)
    (hl : R^3/32 ≤ log p) (i : Bool) :
    p ≠ 2 ∧ 0 ≤ Sieve.offset (mult i) p ∧ Sieve.offset (mult i) p ≤ ε := by
  have h1 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have ht := s.log_size.trans hl
  have hh : 4 ≤ ε * p := by
    rw [s.he,← exp_log h1,← exp_add]
    linarith [add_one_le_exp (-4*R+log p),s.hr]
  have h2 : (2:ℝ) < p := by linarith [ht,log_le_self h1.le,s.hr]
  have hf : 1/(p:ℝ) ≤ 1/2 := by gcongr
  have h3 : 0 < 1-1/(p:ℝ) := by linarith
  have h4 : -log (1-1/(p:ℝ)) ≤ ε/2 := by
    have he := log_le_sub_one_of_pos (inv_pos.mpr h3)
    rw [log_inv] at he
    have h5 : (1-1/(p:ℝ))⁻¹ ≤ 1+ε/2 := by
      rw [inv_eq_one_div,div_le_iff₀ h3]
      field_simp
      linarith [(eps_limits s).1]
    linarith
  have h6 : mult i ≤ 2 := by cases i <;> decide
  refine ⟨by exact_mod_cast (ne_of_gt h2), (Sieve.offset_any h6 hp).1,?_⟩
  cases i <;> simp only [Sieve.offset,mult, Bool.false_eq_true,ite_true,ite_false,
    Nat.cast_one,Nat.cast_ofNat] <;> linarith [s.epos]

end MaxOrder.Packing
