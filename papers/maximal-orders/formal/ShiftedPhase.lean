module

public import LogArc
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section
namespace MaxOrder.Sieve
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-!
## The shifted exponent in Nicolas's two prime sums
The parameter s=1 or s=2 changes the normalized logarithmic correction.
-/
open Real

def offset (s p : ℕ) : ℝ := -(s : ℝ) * log (1 - 1 / (p : ℝ))

def level (Z : ℝ) (s p : ℕ) : ℝ := (Z + log (log p) + offset s p) / log p

def band (L x : ℝ) : ℕ := ⌊L * Int.fract x⌋₊

theorem offset_bounds {s p : ℕ} (hs : s ≤ 2) (hp : 5 ≤ p) :
    0 ≤ offset s p ∧ offset s p ≤ 1 / 2 := by
  have hp' : (5:ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : 0 < (p : ℝ) := by linarith
  have hs' : (s:ℝ) ≤ 2 := by exact_mod_cast hs
  have ht : (1:ℝ) / p ≤ 1/5 := by gcongr
  have hx : 0 < 1 - 1 / (p:ℝ) := by linarith
  have hn := log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [log_inv] at hn
  have he : (1 - 1 / (p:ℝ))⁻¹ ≤ 5/4 := by
    rw [inv_eq_one_div, div_le_div_iff₀ hx (by norm_num)]
    linarith
  have hneg := log_le_sub_one_of_pos hx
  have hnonneg : 0 ≤ -log (1 - 1 / (p:ℝ)) := by
    have : (0:ℝ) ≤ 1 / p := by positivity
    linarith
  unfold offset
  rw [neg_mul, ← mul_neg]
  constructor
  · exact mul_nonneg (by positivity) hnonneg
  · exact (mul_le_mul hs' (by linarith : -log (1 - 1 / (p:ℝ)) ≤ 1/4)
      hnonneg (by norm_num)).trans (by norm_num)

theorem dyadic_logs {P p : ℕ} (hP : 0 < P) (hL : 3000 ≤ log P)
    (hp : p ∈ Ioc P (2*P)) : 5 ≤ p ∧ log P ≤ log p ∧ log p ≤ log P + 1 := by
  obtain ⟨h, h'⟩ := mem_Ioc.mp hp
  have hp' : (P:ℝ) < p := by exact_mod_cast h
  have hp0 := (Nat.cast_pos (α := ℝ)).mpr hP
  have hgt := log_le_self hp0.le
  have h5 : (5:ℝ) ≤ p := by linarith
  refine ⟨by exact_mod_cast h5, log_le_log hp0 hp'.le, ?_⟩
  have h2 : (p:ℝ) ≤ 2 * (P:ℝ) := by exact_mod_cast h'
  have he := log_le_log (hp0.trans hp') h2
  rw [log_mul (by norm_num) hp0.ne'] at he
  linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

theorem offset_shift {L u a : ℝ} (hL : 2 ≤ L) (hu : L ≤ u) (hu' : u ≤ L + 1)
    (ha : 0 ≤ a) (ha' : a ≤ 1/2) :
    |(log u + a) / u - log L / L| ≤ 1 / L := by
  have hl : 0 < L := by linarith
  have hv : 0 < u := hl.trans_le hu
  have hm := log_le_log hl hu
  have hl' := log_le_sub_one_of_pos hl
  have hs := log_nonneg (show 1 ≤ L by linarith)
  have hk := log_le_sub_one_of_pos (div_pos hv hl)
  rw [log_div hv.ne' hl.ne'] at hk
  have hk' : u / L ≤ 3 / 2 := by rw [div_le_div_iff₀ hl (by norm_num)]; linarith
  rw [abs_le]
  constructor
  · field_simp
    nlinarith [mul_le_mul_of_nonneg_left hu' hs, mul_nonneg ha hl.le,
      mul_le_mul_of_nonneg_right hm hl.le]
  · field_simp
    nlinarith [mul_le_mul_of_nonneg_left hu hs,
      mul_le_mul_of_nonneg_right (show log u + a ≤ log L + 1 by linarith) hl.le]

theorem level_shift {P p s : ℕ} (Z : ℝ) (hs : s ≤ 2) (hP : 0 < P)
    (hL : 3000 ≤ log P) (hp : p ∈ Ioc P (2*P)) :
    |level Z s p - Z / log p - log (log P) / log P| ≤ 1 / log P := by
  obtain ⟨hp5, h, h'⟩ := dyadic_logs hP hL hp
  have hoff := offset_bounds hs hp5
  unfold level
  rw [add_assoc, add_div, add_sub_cancel_left]
  exact offset_shift (by linarith) h h' hoff.1 hoff.2

theorem level_ge {P p s : ℕ} {Z : ℝ} (hs : s ≤ 2) (hP : 0 < P)
    (hL : 3000 ≤ log P) (hp : p ∈ Ioc P (2*P)) (hZ : log P + 1 ≤ Z) :
    1 ≤ level Z s p := by
  obtain ⟨hp5, h, h'⟩ := dyadic_logs hP hL hp
  unfold level
  rw [one_le_div (by linarith : 0 < log p)]
  linarith [(offset_bounds hs hp5).1, log_nonneg (show 1 ≤ log p by linarith)]

theorem band_bounds (x : ℝ) {L : ℝ} (hL : 0 < L) :
    band L x ∈ range (⌊L⌋₊ + 1) ∧
    (band L x : ℝ) ≤ L * Int.fract x ∧ L * Int.fract x < (band L x : ℝ) + 1 := by
  have h := Int.fract_nonneg x
  refine ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono ?_)),
    Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
  exact mul_le_of_le_one_right hL.le (Int.fract_lt_one _).le

theorem band_close {L x y : ℝ} {j : ℕ} (hL : 0 < L)
    (hx : |x - y - log L / L| ≤ 1 / L) (hj : band L x = j) :
    ∃ m : ℤ, |y - ((j : ℝ) - log L) / L - m| ≤ 2 / L := by
  refine ⟨⌊x⌋, ?_⟩
  obtain ⟨_, ha, hb⟩ := band_bounds x hL
  rw [hj] at ha hb
  have hlow : (j : ℝ) / L ≤ Int.fract x := by rwa [div_le_iff₀' hL]
  have hhigh : Int.fract x < ((j : ℝ) + 1) / L := by rwa [lt_div_iff₀' hL]
  rw [abs_le] at hx ⊢
  rw [add_div] at hhigh
  rw [sub_div, show (2 : ℝ) / L = 1/L + 1/L by ring]
  constructor <;> linarith [Int.fract_add_floor x]

/-- The primes at a single fractional-part level. -/
def bandPrimes (P : ℕ) (Z : ℝ) (s j : ℕ) :=
  (Ioc P (2*P)).filter (fun p => p.Prime ∧ band (log P) (level Z s p) = j)

theorem band_count {P s : ℕ} (Z : ℝ) (j : ℕ) (hP : 0 < P) (hs : s ≤ 2)
    (hL : 3000 ≤ log P) (hc : Cancellation P (fun p => Z / log p)) :
    ((bandPrimes P Z s j).card : ℝ) ≤ 3856 * (P : ℝ) / (log P)^2 := by
  apply dyadic_arc (((j:ℝ)-log (log P)) / log P) hP hL hc
  intro p hp
  obtain ⟨h, hq, hj⟩ := mem_filter.mp hp
  exact ⟨h, hq, band_close (by linarith) (level_shift Z hs hP hL h) hj⟩

end MaxOrder.Sieve
