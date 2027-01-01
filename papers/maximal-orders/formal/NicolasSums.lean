module

public import PriceChange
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

open Filter Asymptotics

/-!
## Equations (5.20)–(5.23) on page 194 of Nicolas (2000)

The upper limit of each power is inclusive. The proof checks the
maximum over the integers before using natural exponents in the sums.
-/

def alpha (x c : ℝ) (r p : ℕ) := ⌊Sieve.level (log ((x-c)/log x)) r p⌋₊
def nicolas (c : ℝ) (r : ℕ) (x : ℝ) := primeSum x (log ((x-c)/log x)) r
def U := nicolas 0 1
def V := nicolas 1 2
def target (x : ℝ) := x/log x * log (log x)

theorem expand (c : ℝ) (r : ℕ) (x : ℝ) :
    nicolas c r x = ∑ p ∈ primes 1 x, (p:ℝ)^(alpha x c r p - 1) := rfl

theorem alpha_bounds {x c : ℝ} {r p : ℕ}
    (hx : 0 < x) (hX : 100 ≤ log x)
    (hc : 0 ≤ c) (hc' : c ≤ 1) (hr : 1 ≤ r) (hr' : r ≤ 2)
    (hp : p.Prime) (hu : (p:ℝ) ≤ x) :
    1 ≤ alpha x c r p ∧
    ∀ k : ℤ, k ≤ (alpha x c r p : ℤ) ↔
      (p:ℝ)^k ≤ (p / ((p:ℝ)-1))^r * log p * ((x-c)/log x) := by
  have h : Price x (log x) ((x-c)/log x) (log ((x-c)/log x)) c :=
    ⟨hx,rfl,hX,hc,hc',rfl,rfl⟩
  have hh := h.one_level hp hu hr hr'
  have h0 := zero_le_one.trans hh
  have hp1 : (1:ℝ)<p := by exact_mod_cast hp.one_lt
  have hp0 := zero_lt_one.trans hp1
  have hl := log_pos hp1
  have hm := sub_pos.mpr hp1
  have hb := h.bpos
  refine ⟨Nat.le_floor (by simpa using hh),?_⟩
  intro k
  rw [alpha,← Int.floor_toNat,Int.toNat_of_nonneg (Int.floor_nonneg.mpr h0),Int.le_floor,
    ← log_le_log_iff (show 0 < (p:ℝ)^k by positivity) (by positivity),log_zpow,log_mul (by positivity) hb.ne',
    log_mul (by positivity) hl.ne',log_pow]
  have he : (p:ℝ) / (p-1:ℝ) = (1-1/(p:ℝ))⁻¹ := by field_simp
  unfold Sieve.level Sieve.offset
  rw [he,log_inv,le_div_iff₀ hl]
  ring_nf

theorem printed_bounds {x : ℝ} {p : ℕ} (hx : 0 < x) (hX : 100 ≤ log x)
    (hp : p.Prime) (hu : (p:ℝ) ≤ x) :
    (∀ k : ℤ, k ≤ (alpha x 0 1 p : ℤ) ↔
      (p:ℝ)^k ≤ p / ((p:ℝ)-1) * log p * (x / log x)) ∧
    (∀ k : ℤ, k ≤ (alpha x 1 2 p : ℤ) ↔
      (p:ℝ)^k ≤ (p:ℝ)^2 / ((p:ℝ)-1)^2 * log p * ((x-1)/log x)) := by
  constructor
  · simpa only [sub_zero, pow_one] using (alpha_bounds hx hX
      (le_refl (0:ℝ)) zero_le_one (le_refl 1) (by decide) hp hu).2
  · simpa only [div_pow] using (alpha_bounds hx hX
      zero_le_one (le_refl (1:ℝ)) (by decide) (le_refl 2) hp hu).2

theorem relative_transfer {S B T L R b : ℝ} (hT : 0 < T)
    (hr : 100 ≤ R) (hL : R ≤ L) (hL' : L ≤ R+1)
    (hb : 0 < b) (hb' : b ≤ 1) (hbt : B = b*T) (hbr : (1-b)*R ≤ 1)
    (h : |S/B-R| ≤ 600*R / log R) :
    |S/(T*L)-1| ≤ 1300 / log L := by
  have rp : 0 < R := by linarith
  have lp : 0 < L := by linarith
  have lr : 0 < log R := log_pos (by linarith)
  have ll : 0 < log L := log_pos (by linarith)
  have hl : log L ≤ 2*log R := by
    have ht : L ≤ R^2 := by nlinarith
    have huu := log_le_log lp ht
    rw [log_pow] at huu
    push_cast at huu
    linarith
  have h0 : 1 ≤ R / log R := (one_le_div lr).mpr (by linarith [log_le_sub_one_of_pos rp])
  have h1 : |S/T - L| ≤ 602*(R / log R) := by
    have he : S/T = b*(S/B) := by rw [hbt]; field_simp
    have hh := mul_le_mul_of_nonneg_left h hb.le
    rw [mul_div_assoc] at hh
    have hl1 := mul_le_mul_of_nonneg_right hb' (show 0 ≤ 600*(R/log R) by positivity)
    rw [← abs_of_pos hb] at hh
    rw [← abs_mul,abs_of_pos hb,mul_sub,← he] at hh
    rw [abs_le] at hh ⊢
    have h2 := mul_le_mul_of_nonneg_right hb' rp.le
    constructor <;> linarith
  have h2 : 602*(R/log R) ≤ 1300*L/log L := by
    rw [← mul_div_assoc, div_le_div_iff₀ lr ll]
    linarith [mul_le_mul_of_nonneg_left hl rp.le,mul_le_mul_of_nonneg_right hL lr.le,
      mul_pos rp lr]
  rw [show S/(T*L) = S/T/L by ring]
  rw [show S/T/L-1=(S/T-L)/L by field_simp, abs_div,abs_of_pos lp,
    div_le_iff₀ lp, div_mul_eq_mul_div]
  exact h1.trans h2

theorem Price.relative {x X B Z c S : ℝ} (h : Price x X B Z c) (hr : 100 ≤ log Z)
    (hs : |S/B-log Z| ≤ 600*log Z / log (log Z)) :
    |S/target x-1| ≤ 1300 / log (log (log x)) := by
  have hx := h.hx
  have hX := h.xpos
  let b := (x-c)/x
  have hb : 0 < b := div_pos (by linarith [h.big,h.hc']) hx
  have hb' : b ≤ 1 := (div_le_one hx).mpr (by linarith [h.hc])
  have he : B = b*(x/X) := by
    rw [h.eqB]
    unfold b
    field_simp
  have hm : (1-b)*log Z ≤ 1 := by
    have hl : 0 < Z := by linarith [h.h100,h.half]
    have ht : log Z ≤ x := by
      linarith [log_le_sub_one_of_pos hl,h.upper,h.hX,log_le_sub_one_of_pos hx]
    rw [show 1-b = c/x by unfold b;field_simp;ring, div_mul_eq_mul_div,div_le_iff₀ hx]
    nlinarith [h.hc',h.hc]
  rw [target,← h.hX]
  exact relative_transfer (by positivity) hr h.logarithms.1 h.logarithms.2 hb hb' he hm hs

theorem eventual_price {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) :
    ∀ᶠ x : ℝ in atTop, Price x (log x) ((x-c)/log x) (log ((x-c)/log x)) c := by
  filter_upwards [eventually_ge_atTop (1:ℝ), tendsto_log_atTop.eventually
    (eventually_ge_atTop (100:ℝ))] with x h0 h1
  exact ⟨zero_lt_one.trans_le h0,rfl,h1,hc,hc',rfl,rfl⟩

theorem log_price_grows {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) :
    Tendsto (fun x => log ((x-c)/log x)) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ (tendsto_log_atTop.atTop_div_const (by norm_num : (0:ℝ)<2))
  filter_upwards [eventual_price hc hc'] with x h
  change log x / 2 ≤ log ((x-c)/log x)
  linarith [h.half]

theorem relative_error (hin : PsiBound) {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) {r : ℕ}
    (hr : r ≤ 2) :
    ∀ᶠ x : ℝ in atTop, |nicolas c r x / target x - 1| ≤ 1300 / log (log (log x)) := by
  have ht := tendsto_log_atTop.comp (log_price_grows hc hc')
  filter_upwards [eventual_price hc hc', ht.eventually (scales hin),
    ht.eventually (eventually_ge_atTop (4^100:ℝ))] with x h s hR
  let B := (x-c)/log x
  let Z := log B
  let R := log Z
  change 4^100 ≤ R at hR
  change Scale R (exp R) (exp (exp R)) (1/R) (exp (-4*R)) at s
  have hb : 0 < B := h.bpos
  have hz : 0 < Z := by
    unfold Z B
    linarith [h.h100,h.half]
  have he : exp R = Z := exp_log hz
  rw [he,show exp Z = B from exp_log hb] at s
  have h1 : 1 ≤ x := by linarith [h.big]
  exact h.relative s.hr (s.total_error hR hr h1 h.fits h.half h.fits_top)

theorem asymptotic_sum (hin : PsiBound) {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1)
    {r : ℕ} (hr : r ≤ 2) : nicolas c r ~[atTop] target := by
  have hp : ∀ᶠ x : ℝ in atTop, target x ≠ 0 := by
    filter_upwards [eventual_price hc hc'] with x h
    have h0 := h.hx
    have h1 := h.xpos
    have h2 : 0 < log (log x) := log_pos (by linarith [h.h100])
    unfold target
    positivity
  rw [isEquivalent_iff_tendsto_one hp,tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    ((tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_log_atTop)).const_div_atTop 1300)
  simpa only [Real.norm_eq_abs, Pi.div_apply, Function.comp_apply] using
    relative_error hin hc hc' hr

end MaxOrder.Main
