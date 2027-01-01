module

public import SpectrumDominance

/-! A positive uniform order forces growth away from one. Later records inherit the same lower tests. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Record
open Sumsets.Back Sumsets.MulGrid Sumsets.Spectra.Cut Sumsets.Spectra.History

variable {z x y a b d l X A W : ℝ} {p : ℕ → ℚ} {q r : ℚ} {Y T L S U : ℕ → ℝ}

theorem measured (hz : Irrational z) (hx : 1 ≤ x) (hd : 0 ≤ d) (ha : d < f z x) :
    ∀ᶠ X in atTop, 2 ≤ X ∧ ∃ q : ℚ, Q q < X ∧ loss z x q ≤ 1/(2*X^d) := by
  obtain ⟨b,hb,he⟩ := below_order hz hx hd ha
  filter_upwards [he,eventually_ge_atTop 2,
    (tendsto_rpow_atTop (sub_pos.mpr hb)).eventually (eventually_ge_atTop 2)] with
    X h hX h₂
  obtain ⟨q,hq⟩ := h
  have hp : 0 < X := by linarith only [hX]
  rw [Real.rpow_sub hp,le_div_iff₀ (by positivity)] at h₂
  exact ⟨hX,q,hq.1,(link_iff.mp hq).2.trans
    (one_div_le_one_div_of_le (by positivity) h₂)⟩

namespace Run
variable (h : Run z x p)
include h

theorem supplies (i : ℕ) (he : ∃ q, Q q < Q (p (i+1)) ∧
    loss z x q ≤ 1/(2*Q (p (i+1))^d)) :
    x+d*total p i ≤ ratio z p i := by
  obtain ⟨q,hq,hb⟩ := he
  have hp : 0 < Q (p i) := pos _
  have hp' : 0 < Q (p (i+1)) := pos _
  have hh := (h.follows hq).trans hb
  rw [one_div_le_one_div (by positivity) (by positivity),mul_le_mul_iff_right₀ (by norm_num),
    ← h.exact_total i,← Real.rpow_mul hp.le] at hh
  linarith only [exp_le (h.base i) hh]

theorem floor (hd : 0 ≤ d) (ha : d < f z x) :
    ∀ᶠ i in atTop, x+d*total p i ≤ ratio z p i := by
  have ht := h.diverges.comp (tendsto_add_atTop_nat 1)
  filter_upwards [ht.eventually (measured h.irr h.arg hd ha)] with i hi
  exact h.supplies i hi.2

theorem wide (ho : z ∈ Exact (1+W)) (hx : x < W) (ha : 0 < f z x)
    (hl : 1 < l) (ht : ∀ n, l ≤ ratio z p n) :
    ∃ M, RangeBounds (ratio z p) (total p) l M := by
  have hE : ∀ᶠ n in atTop, total p n ≤ (W+1-x)/(f z x/2) := by
    filter_upwards [h.floor (half_pos ha).le (half_lt_self ha),
      (h.high ho hx).1 _ (lt_add_one _)] with n hn he
    rw [le_div_iff₀ (half_pos ha)]
    linarith only [hn,he]
  obtain ⟨M,hM⟩ := (isBoundedUnder_of_eventually_le hE).bddAbove_range
  exact ⟨M,hl,fun n => ⟨ht n,h.clipped n,hM (mem_range_self n)⟩⟩

theorem trace (hl : 1 < l) (ht : ∀ n, l ≤ ratio z p n) :
    Trace z l p (ratio z p) (total p) :=
  ⟨hl,fun n => ⟨ht n,h.clipped n⟩,h.exact_total,h.diverges,fun n => (h.value n).2⟩

theorem starts : Starts (fun i => Q (p i)) (total p) 1 :=
  ⟨fun i => (h.base i).le,h.mono,h.diverges,fun i => (h.exact_total i).le,
    fun i => by rw [one_mul,h.exact_total],le_rfl⟩

end Run

theorem retain (hz : Irrational z) (hx : 1 ≤ x) (ha : 0 < f z x) :
    ∃ p, Run z x p ∧ ∀ i, 1+f z x/2 ≤ ratio z p i := by
  obtain ⟨X,hX⟩ := eventually_atTop.mp
    (measured hz hx (half_pos ha).le (half_lt_self ha))
  obtain ⟨d,hd,h⟩ := below_order hz hx le_rfl ha
  obtain ⟨p,hp,hp'⟩ := run_above hz hx hd h X
  refine ⟨p,hp,?_⟩
  intro i
  have he := hX _ (hp'.le.trans (hp.mono.monotone (Nat.zero_le (i+1))))
  have hu : 1 ≤ total p i := exp_le (hp.base i) (by
    rw [Real.rpow_one,hp.exact_total]
    exact (hp.grows i).le)
  exact le_trans (add_le_add hx (le_mul_of_one_le_right (half_pos ha).le hu))
    (hp.supplies i he.2)

end Sumsets.Spectra.Record
