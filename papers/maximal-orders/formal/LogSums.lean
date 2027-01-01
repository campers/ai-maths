module

public import LogJet
public import SmallPrimes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section
namespace MaxOrder.Osc
open Finset Real

open scoped ComplexConjugate

theorem signal_sign (k : ℕ) (C m a : ℝ) (n : ℕ) :
    ‖signal (fun x => (-1)^k * C * (log (m*x))⁻¹) a n‖ =
    ‖signal (fun x => C * (log (m*x))⁻¹) a n‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← ih, ← Complex.norm_conj (signal (fun x => (-1)^k * C * (log (m*x))⁻¹) a n)]
    simp only [signal, map_sum, unit_conj, pow_succ, mul_neg_one, neg_mul]

theorem log_test {m a M L C t : ℝ} {k n : ℕ}
    (hm : 0 < m) (hM : exp (32*((k:ℝ)+1)*t) ≤ M)
    (hL : 1 ≤ L) (ha : M ≤ a) (hb : a+n ≤ 3*M) (hn : (n:ℝ) ≤ 2*M)
    (hlog : log (m*M) = L) (ht : 1 ≤ t)
    (hlo : exp (8*((k:ℝ)+1)^2*t) ≤ C)
    (hup : C ≤ 8*L*exp (8*((k:ℝ)+1)^2*t))
    (h1 : 3^(k+1)*(L+2)^2 ≤ exp t)
    (h2 : 8*L*((2:ℝ)*k+3)^k ≤ exp t) :
    ‖signal (fun x => C * (log (m*x))⁻¹) a n‖ ≤ 8*M*loss t k := by
  have hp := (exp_pos _).trans_le hM
  have hC := (exp_pos _).trans_le hlo
  have hl := zero_lt_one.trans_le hL
  rw [← signal_sign (k+1)]
  apply high_derivative ht hM hn (by positivity) (by positivity)
    (reciprocal_control hm hp hL hC ha hb hlog k)
  · rw [exp_sub, mul_pow, div_mul_eq_mul_div, div_le_div_iff₀ (exp_pos _) (by positivity)]
    calc
      _ = exp (8*((k:ℝ)+1)^2*t) * M^(k+1) * (3^(k+1)*(L+2)^2) := by ring
      _ ≤ _ := by gcongr
  · rw [div_mul_cancel₀ _ (by positivity), exp_add]
    calc
      _ ≤ (8*L*exp (8*((k:ℝ)+1)^2*t))*((2:ℝ)*k+3)^k := by gcongr
      _ = exp (8*((k:ℝ)+1)^2*t) * (8*L*((2:ℝ)*k+3)^k) := by ring
      _ ≤ _ := by gcongr

theorem interval_wave (P m h : ℕ) (Z : ℝ) :
    (∑ u ∈ Ioc (P/m) (2*P/m), Sieve.wave (h * (Z / log (↑(m*u : ℕ))))) =
    signal (fun x => (2*π*h*Z) * (log (m*x))⁻¹) (↑(P/m:ℕ)+1) (2*P/m-P/m) := by
  rw [← Ico_add_one_add_one_eq_Ioc, sum_Ico_eq_sum_range, Nat.add_sub_add_right, signal]
  apply sum_congr rfl
  intro j _
  simp only [Sieve.wave, unit, Nat.cast_mul, Nat.cast_add, Nat.cast_one, div_eq_mul_inv]
  congr 3
  ring

theorem interval_bounds {P m : ℕ} (hm : 0 < m) (hM : 1 ≤ (P:ℝ)/m) :
    (P:ℝ)/m ≤ ↑(P/m:ℕ) + (1:ℝ) ∧
    ↑(P/m:ℕ) + 1 + (↑(2*P/m-P/m:ℕ):ℝ) ≤ 3*((P:ℝ)/m) ∧
    (↑(2*P/m-P/m:ℕ):ℝ) ≤ 2*((P:ℝ)/m) := by
  have h2 := (Sieve.floor_error (2*P) hm).1
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc] at h2
  rw [Nat.cast_sub (Nat.div_le_div_right (by omega : P ≤ 2*P))]
  exact ⟨(Sieve.floor_error P hm).2.le, by linarith,
    by linarith [Nat.cast_nonneg (α := ℝ) (P/m)]⟩

theorem scale_width {P m : ℕ} {L t : ℝ} {k : ℕ}
    (hP : 0 < P) (hm : 0 < m) (hm' : (m:ℝ) ≤ exp (L/5))
    (hlog : log P = L) (hw : 40*((k:ℝ)+1)*t ≤ L) :
    exp (32*((k:ℝ)+1)*t) ≤ (P:ℝ)/m := by
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ exp (32*((k:ℝ)+1)*t) * exp (L/5) := by gcongr
    _ ≤ exp L := by rw [← exp_add, exp_le_exp]; linarith
    _ = _ := hlog ▸ exp_log (by positivity)

theorem log_interval {P m h : ℕ} {L t R : ℝ} {k : ℕ}
    (hP : 0 < P) (hm : 0 < m) (hm' : (m:ℝ) ≤ exp (L/5))
    (hh : 0 < h) (hh' : (h:ℝ) ≤ L) (hlog : log P = L) (hL : 1 ≤ L)
    (ht : 1 ≤ t) (hR : R = 8*((k:ℝ)+1)^2*t) (hw : 40*((k:ℝ)+1)*t ≤ L)
    (h1 : 3^(k+1)*(L+2)^2 ≤ exp t) (h2 : 8*L*((2:ℝ)*k+3)^k ≤ exp t) :
    ‖∑ u ∈ Ioc (P/m) (2*P/m), Sieve.wave (h * (exp R / log (↑(m*u : ℕ))))‖ ≤
      8*((P:ℝ)/m)*loss t k := by
  rw [interval_wave]
  have hM := scale_width hP hm hm' hlog hw
  have hp : 0 < t := zero_lt_one.trans_le ht
  have hm0 : (0:ℝ) < m := by positivity
  have hM0 := (one_le_exp_iff.mpr (by positivity : 0 ≤ 32*((k:ℝ)+1)*t)).trans hM
  obtain ⟨ha,hb,hn⟩ := interval_bounds hm hM0
  refine log_test hm0 hM hL ha hb hn ?_ ht ?_ ?_ h1 h2
  · rw [mul_div_cancel₀ _ hm0.ne', hlog]
  · rw [← hR]
    apply le_mul_of_one_le_left (exp_pos R).le
    have h3 : (1:ℝ) ≤ h := by exact_mod_cast hh
    nlinarith [two_le_pi]
  · rw [← hR]
    have h4 := pi_le_four
    gcongr
    linarith

theorem saved {P m : ℕ} {L t : ℝ} {k : ℕ} (hL : 1 ≤ L)
    (hs : 8*L^5 ≤ exp (t/2^k)) :
    8*((P:ℝ)/m)*loss t k ≤ (P / L^5) / m := by
  have hl := zero_lt_one.trans_le hL
  rw [loss, neg_div, exp_neg]
  calc
    _ = ((P:ℝ)/m) * (8 / exp (t/2^k)) := by ring
    _ ≤ ((P:ℝ)/m) * (1 / L^5) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rwa [div_le_div_iff₀ (exp_pos _) (by positivity), one_mul]
    _ = _ := by rw [div_right_comm (P:ℝ)]; ring

end MaxOrder.Osc
