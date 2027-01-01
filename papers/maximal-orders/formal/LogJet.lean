module

public import HighDerivative
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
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

/-!
## All derivatives of a reciprocal logarithm

The jet of order n at indices a, b is the nth derivative of
1/(x^(a+1) * log(m*x)^(b+2)), multiplied by (-1)^n.
All recurrence coefficients are nonnegative.
-/

def jet (m : ℝ) : ℕ → ℕ → ℕ → ℝ → ℝ
  | 0, a, b, x => 1 / (x^(a+1) * log (m*x)^(b+2))
  | n+1, a, b, x => ((a:ℝ)+1) * jet m n (a+1) b x +
                     ((b:ℝ)+2) * jet m n (a+1) (b+1) x

theorem log_deriv {m x : ℝ} (hm : 0 < m) (hx : 0 < x) :
    HasDerivAt (fun x => log (m*x)) (1/x) x := by
  have h := ((hasDerivAt_id' x).const_mul m).log (by positivity)
  simpa only [mul_one, ← mul_div_mul_left (1:ℝ) x hm.ne'] using h

theorem jet_initial {m x : ℝ} (hm : 0 < m) (hx : 0 < x) (hl : 0 < log (m*x))
    (a b : ℕ) :
    HasDerivAt (jet m 0 a b) (-jet m 1 a b x) x := by
  have ht := ((hasDerivAt_id' x).fun_pow (a+1)).mul
    ((log_deriv hm hx).fun_pow (b+2))
  have hd := ht.inv (by simp only [Pi.mul_apply]; positivity)
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Nat.add_sub_cancel, mul_one] at hd
  have he : (jet m 0 a b) =
      (fun t : ℝ => t^(a+1) * log (m*t)^(b+2))⁻¹ := by
    funext t
    simp [jet]
  rw [he]
  convert hd using 1
  simp only [jet, Pi.mul_apply, show b+2-1 = b+1 by omega]
  field_simp
  ring

theorem jet_deriv {m x : ℝ} (hm : 0 < m) (hx : 0 < x) (hl : 0 < log (m*x))
    (n a b : ℕ) :
    HasDerivAt (jet m n a b) (-jet m (n+1) a b x) x := by
  induction n generalizing a b with
  | zero => exact jet_initial hm hx hl a b
  | succ n ih =>
    have h := ((ih (a+1) b).const_mul ((a:ℝ)+1)).add
      ((ih (a+1) (b+1)).const_mul ((b:ℝ)+2))
    rw [show -jet m (n+1+1) a b x =
        ((a:ℝ)+1) * (-jet m (n+1) (a+1) b x) +
        ((b:ℝ)+2) * (-jet m (n+1) (a+1) (b+1) x) by rw [jet]; ring]
    exact h

theorem jet_lower {m x : ℝ} (hx : 0 < x) (hl : 0 < log (m*x))
    (n a b : ℕ) :
    1 / (x^(a+1+n) * log (m*x)^(b+2)) ≤ jet m n a b x := by
  induction n generalizing a b with
  | zero => exact le_rfl
  | succ n ih =>
    have hp := ih (a+1) b
    have hq := ih (a+1) (b+1)
    have hj : 0 ≤ jet m n (a+1) b x := le_trans (by positivity) hp
    have hk : 0 ≤ jet m n (a+1) (b+1) x := le_trans (by positivity) hq
    rw [jet, show a+1+(n+1) = a+1+1+n by omega]
    exact hp.trans ((le_mul_of_one_le_left hj (by simp)).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) hk)))

theorem jet_upper {m x D : ℝ} (hx : 0 < x) (hl : 1 ≤ log (m*x))
    (n a b : ℕ) (hD : (a:ℝ)+b+2*n+3 ≤ D) :
    jet m n a b x ≤ D^n / x^(a+1+n) := by
  induction n generalizing a b with
  | zero =>
    rw [jet, pow_zero, add_zero]
    exact one_div_le_one_div_of_le (by positivity)
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl))
  | succ n ih =>
    have hd : 0 ≤ D := le_trans (by positivity) hD
    push_cast at hD
    have hp := ih (a+1) b (by push_cast; linarith)
    have hq := ih (a+1) (b+1) (by push_cast; linarith)
    rw [jet, show a+1+(n+1) = a+1+1+n by omega]
    refine (add_le_add (mul_le_mul_of_nonneg_left hp (by positivity))
      (mul_le_mul_of_nonneg_left hq (by positivity))).trans ?_
    rw [← add_mul, pow_succ', mul_div_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith [Nat.cast_nonneg (α := ℝ) n]

theorem invlog_deriv {m x : ℝ} (hm : 0 < m) (hx : 0 < x) (hl : 0 < log (m*x)) :
    HasDerivAt (fun t => (log (m*t))⁻¹) (-jet m 0 0 0 x) x := by
  have h := (log_deriv hm hx).inv hl.ne'
  convert h using 1
  simp only [jet, zero_add, pow_one]
  field_simp

theorem jet_part {m a b : ℝ} (hm : 0 < m)
    (hx : ∀ x ∈ Set.Icc a b, 0 < x ∧ 1 ≤ log (m*x))
    {l u C : ℝ} (n k : ℕ)
    (hb : Control a b l u 0 (fun x => C * jet m (n+k) 0 0 x)) :
    Control a b l u k (fun x => (-1)^k * C * jet m n 0 0 x) := by
  induction k generalizing n with
  | zero => simpa only [pow_zero, one_mul, add_zero] using hb
  | succ k ih =>
    refine ⟨fun x => (-1)^k * C * jet m (n+1) 0 0 x, ?_, ih (n+1) ?_⟩
    · intro x h
      obtain ⟨hp,hl⟩ := hx x h
      have ht := (jet_deriv hm hp (zero_lt_one.trans_le hl) n 0 0).const_mul ((-1:ℝ)^(k+1)*C)
      convert ht using 1
      rw [pow_succ]
      ring
    · rwa [show n+1+k = n+(k+1) by omega]

/-- Chain of derivatives for the signed reciprocal logarithm. -/
theorem reciprocal_chain {m a b : ℝ} (hm : 0 < m)
    (hx : ∀ x ∈ Set.Icc a b, 0 < x ∧ 1 ≤ log (m*x))
    {l u C : ℝ} (k : ℕ)
    (hb : Control a b l u 0 (fun x => C * jet m k 0 0 x)) :
    Control a b l u (k+1) (fun x => (-1)^(k+1) * C * (log (m*x))⁻¹) := by
  refine ⟨fun x => (-1)^k * C * jet m 0 0 0 x, ?_, jet_part hm hx 0 k (by simpa)⟩
  intro x h
  obtain ⟨hp,hl⟩ := hx x h
  have hd := (invlog_deriv hm hp (zero_lt_one.trans_le hl)).const_mul ((-1:ℝ)^(k+1)*C)
  convert hd using 1
  rw [pow_succ]
  ring

theorem reciprocal_control {m a b M L C : ℝ} (hm : 0 < m) (hM : 0 < M)
    (hL : 1 ≤ L) (hC : 0 < C) (ha : M ≤ a) (hb : b ≤ 3*M) (hlog : log (m*M) = L)
    (k : ℕ) :
    Control a b (C / ((3*M)^(k+1) * (L+2)^2))
      (C*((2:ℝ)*k+3)^k / M^(k+1)) (k+1) (fun x => (-1)^(k+1) * C * (log (m*x))⁻¹) := by
  have hlow (x : ℝ) (hx : x ∈ Set.Icc a b) : 0 < x ∧ 1 ≤ log (m*x) := by
    have h := ha.trans hx.1
    exact ⟨hM.trans_le h, hL.trans (hlog ▸ log_le_log (mul_pos hm hM)
      (mul_le_mul_of_nonneg_left h hm.le))⟩
  apply reciprocal_chain hm hlow
  constructor
  · apply decreasing (g := fun x => C * -jet m (k+1) 0 0 x)
    · intro x hx
      obtain ⟨hp,hl⟩ := hlow x hx
      exact (jet_deriv hm hp (zero_lt_one.trans_le hl) k 0 0).const_mul C
    · intro x hx
      obtain ⟨hp,hl⟩ := hlow x hx
      have he := jet_lower hp (zero_lt_one.trans_le hl) (k+1) 0 0
      refine mul_nonpos_of_nonneg_of_nonpos hC.le (neg_nonpos.mpr (le_trans ?_ he))
      have : 0 < log (m*x) := zero_lt_one.trans_le hl
      positivity
  · intro x hx
    obtain ⟨hp,hl⟩ := hlow x hx
    have hh : 0 < log (m*x) := zero_lt_one.trans_le hl
    have h1 : M ≤ x := ha.trans hx.1
    have h2 : x ≤ 3*M := hx.2.trans hb
    have hu : log (m*x) ≤ L+2 := by
      have ht : m*x ≤ 3*(m*M) := by nlinarith
      have he := log_le_log (mul_pos hm hp) ht
      rw [log_mul (show (3:ℝ) ≠ 0 by norm_num) (by positivity : m*M ≠ 0), hlog] at he
      linarith [log_le_sub_one_of_pos (show (0:ℝ)<3 by norm_num)]
    have hlt := jet_lower hp hh k 0 0
    have hut := jet_upper (D := (2:ℝ)*k+3) hp hl k 0 0 (by simp)
    rw [show 0+1+k=k+1 by omega] at hlt hut
    constructor
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left hlt hC.le)
      rw [← mul_div_assoc, mul_one]
      gcongr
    · refine (mul_le_mul_of_nonneg_left hut hC.le).trans ?_
      rw [← mul_div_assoc]
      gcongr

end MaxOrder.Osc
