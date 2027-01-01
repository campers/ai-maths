module

public import Difference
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
## A first derivative estimate for short rotations

Euler's first-order estimate gives an inexpensive alternative to evaluating the
inverse of a geometric difference. The error is at most the largest phase step
times the length. Our applications have an exponentially small upper slope.
-/

def unit (x : ℝ) := Complex.exp ((x : ℂ) * Complex.I)

def signal (f : ℝ → ℝ) (a : ℝ) (n : ℕ) : ℂ :=
  ∑ j ∈ range n, unit (f (a + j))

theorem norm_unit (x : ℝ) : ‖unit x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem unit_add (x y : ℝ) : unit (x+y) = unit x * unit y := by
  simp only [unit, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem norm_signal (f : ℝ → ℝ) (a : ℝ) (n : ℕ) : ‖signal f a n‖ ≤ n := by
  refine (norm_sum_le _ _).trans ?_
  simp [norm_unit]

theorem unit_remainder (x : ℝ) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    ‖(r:ℂ)⁻¹ * (unit (x+r) - unit x) - Complex.I * unit x‖ ≤ r := by
  have hn : ‖(r:ℂ) * Complex.I‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, Complex.norm_I, mul_one]
  have h := Complex.norm_exp_sub_one_sub_id_le (hn.trans_le hr')
  rw [hn] at h
  have hr0 : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [unit_add, show (r:ℂ)⁻¹ * (unit x * unit r - unit x) - Complex.I * unit x =
        (r:ℂ)⁻¹ * unit x * (unit r - 1 - (r:ℂ)*Complex.I) by
          field_simp,
    norm_mul, norm_mul, norm_unit, mul_one, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hr]
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans (by field_simp; rfl)

/-- Abel's telescoping estimate, keeping the final term separate. -/
theorem weighted_end (z : ℕ → ℂ) (w : ℕ → ℝ) (hz : ∀ j, ‖z j‖ = 1)
    (n : ℕ) (hw : ∀ i ≤ n, 0 ≤ w i) (hm : ∀ i < n, w i ≤ w (i+1)) :
    ‖(∑ j ∈ range (n+1), (w j : ℂ) * (z (j+1)-z j)) - (w n : ℂ) * z (n+1)‖ ≤ w n := by
  induction n with
  | zero =>
    rw [sum_range_succ, sum_range_zero, zero_add]
    rw [show (w 0:ℂ) * (z (0+1)-z 0) - (w 0:ℂ) * z (0+1) =
        -((w 0:ℂ) * z 0) by ring]
    rw [norm_neg, norm_mul, hz, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
      (hw 0 le_rfl)]
  | succ n ih =>
    have hh := ih (fun i hi => hw i (by omega)) (fun i hi => hm i (by omega))
    let s := ∑ j ∈ range (n+1), (w j : ℂ) * (z (j+1)-z j)
    rw [sum_range_succ]
    change ‖s + _ - _‖ ≤ _
    rw [show s + (w (n+1):ℂ)*(z (n+1+1)-z (n+1)) - (w (n+1):ℂ)*z (n+1+1) =
         (s - (w n:ℂ)*z (n+1)) - (↑(w (n+1) - w n):ℂ) * z (n+1) by
           push_cast
           ring]
    refine (norm_sub_le ..).trans ?_
    rw [norm_mul, hz, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (hm n (by omega)))]
    change ‖s - (w n:ℂ)*z (n+1)‖ ≤ w n at hh
    linarith

theorem weighted_sum (z : ℕ → ℂ) (w : ℕ → ℝ) (hz : ∀ j, ‖z j‖ = 1)
    (n : ℕ) {W : ℝ} (hW : 0 ≤ W) (hw : ∀ i < n, 0 ≤ w i ∧ w i ≤ W)
    (hm : ∀ i, i+1 < n → w i ≤ w (i+1)) :
    ‖∑ j ∈ range n, (w j : ℂ) * (z (j+1)-z j)‖ ≤ 2*W := by
  cases n with
  | zero => simp; positivity
  | succ n =>
    have hh := weighted_end z w hz n (fun i hi => (hw i (by omega)).1)
      (fun i hi => hm i (by omega))
    refine (norm_le_norm_sub_add _ ((w n:ℂ)*z (n+1))).trans ?_
    obtain ⟨hp,hb⟩ := hw n (by omega)
    rw [norm_mul, hz, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp]
    linarith

/-- The error term n u avoids any estimate on the cotangent near zero. -/
theorem first_test {f : ℝ → ℝ} {l u a : ℝ} {n : ℕ}
    (hc : Control a (a + n) l u 1 f) (hl : 0 < l) (hu : u ≤ 1) :
    ‖signal f a n‖ ≤ 2 * l⁻¹ + n * u := by
  let z : ℕ → ℂ := fun i => unit (f (a + i))
  let r : ℕ → ℝ := fun i => delta 1 f (a + i)
  let w : ℕ → ℝ := fun i => (r i)⁻¹
  have hz (i : ℕ) : ‖z i‖ = 1 := norm_unit _
  have hδ : Control a (a + n - 1) (l*1) (u*1) 0 (delta 1 f) :=
    control_delta hc zero_lt_one le_rfl (by linarith)
  rw [mul_one, mul_one] at hδ
  obtain ⟨hmono, hr⟩ := hδ
  have hind (i : ℕ) (hi : i < n) : a + (i : ℝ) ∈ Set.Icc a (a + n - 1) := by
    have h : (i : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_iff.mpr hi
    exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) i], by linarith⟩
  have hr' (i : ℕ) (hi : i < n) : l ≤ r i ∧ r i ≤ u := hr _ (hind i hi)
  have hw (i : ℕ) (hi : i < n) : 0 ≤ w i ∧ w i ≤ l⁻¹ :=
    ⟨inv_nonneg.mpr (hl.trans_le (hr' i hi).1).le,
      inv_anti₀ hl (hr' i hi).1⟩
  have hm (i : ℕ) (hi : i+1 < n) : w i ≤ w (i+1) :=
    inv_anti₀ (hl.trans_le (hr' _ hi).1)
      (hmono (hind i (by omega)) (hind (i+1) hi) (by push_cast; linarith))
  have hmain := weighted_sum z w hz n (inv_nonneg.mpr hl.le) hw hm
  have herr (j : ℕ) (hj : j ∈ range n) :
      ‖(w j : ℂ) * (z (j+1)-z j) - Complex.I * z j‖ ≤ u := by
    obtain ⟨h1, h2⟩ := hr' j (mem_range.mp hj)
    have h := (unit_remainder (f (a+j)) (hl.trans_le h1) (h2.trans hu)).trans h2
    have he : f (a + (j:ℝ)) + r j = f (a + ↑(j+1:ℕ)) := by
      dsimp [r, delta]
      push_cast
      rw [add_sub_cancel, add_assoc]
    rw [he] at h
    simpa only [w, z, Complex.ofReal_inv] using h
  have hsum := norm_sum_le_of_le (n := fun _ => u) (range n) herr
  rw [sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at hsum
  have hb := norm_sub_le (∑ j ∈ range n, (w j:ℂ) * (z (j+1)-z j))
      ((∑ j ∈ range n, (w j:ℂ) * (z (j+1)-z j)) - Complex.I * ∑ j ∈ range n, z j)
  rw [sub_sub_cancel, norm_mul, Complex.norm_I, one_mul] at hb
  exact hb.trans (add_le_add hmain hsum)

end MaxOrder.Osc
