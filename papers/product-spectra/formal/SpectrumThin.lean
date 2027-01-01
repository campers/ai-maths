module

public import SpectrumHorizon

/-! Every collection of exact histories with frequently low rates satisfies the corresponding dimension bound. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.History
open Sumsets.Back MeasureTheory.Measure

variable {d l η A C B X R H Y z : ℝ} {q r : ℚ} {ε : ℝ≥0∞} {n : ℕ}

variable {T L S : ℕ → ℝ} {p : ℕ → ℚ} {a : ℝ}

namespace Trace
variable (h : Trace z l p T L)
include h

theorem top (hs : Costs T L S) (n : ℕ) : S n ≤ 1 := by
  induction n with
  | zero => exact hs.1.2
  | succ n ih =>
    have hh := h.low.trans_le ((h.rates n).1.trans (h.rates n).2)
    apply le_of_mul_le_mul_right _ (zero_lt_one.trans hh)
    rw [hs.2,one_mul]
    linarith only [ih,(h.rates n).2]

theorem terminal (ha : 0 ≤ a) (hd : a < d) (hη : η = d-a)
    (hv : ENNReal.ofReal (2/Q (p n)) ≤ ε) (hw : 2^d ≤ Q (p n)^η)
    (hn : rate T S n < a) :
    z ∈ stage l d η ε 0 (p n) (Q (p n)^S n) := by
  have he := sub_pos.mpr hd
  have h₁ := h.low.trans_le (h.rates n).1
  have h₂ := den (p n)
  have hp : 0 < Q (p n) := pos _
  have hh := h.hit n
  rw [stage]
  constructor
  · refine le_trans (ENNReal.ofReal_le_ofReal ?_) hv
    have hd' := Real.self_le_rpow_of_one_le (den (p n))
      (show 1 ≤ T n+1 by linarith only [h₁])
    exact (mul_le_mul_of_nonneg_left
      (hh.trans (one_div_le_one_div_of_le hp hd')) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  have ht := (div_lt_iff₀ (show 0 < 1+T n by linarith only [h₁])).mp hn
  apply le_trans (Real.rpow_le_rpow (by positivity)
    (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)) (ha.trans hd.le))
  rw [mul_one_div,Real.div_rpow (by norm_num) (by positivity),← Real.rpow_mul hp.le]
  apply le_trans (div_le_div_of_nonneg_right hw (by positivity))
  rw [← Real.rpow_sub hp,← Real.rpow_two,← Real.rpow_add hp,← Real.rpow_sub hp]
  apply Real.rpow_le_rpow_of_exponent_le h₂
  nlinarith only [ht,hη,mul_pos (sub_pos.mpr h₁) he]

theorem recurrent_of_low (hs : Costs T L S) (ha : 0 ≤ a) (hd : a < d)
    (hf : ∃ᶠ n in atTop, rate T S n < a) (m : ℕ) :
    z ∈ recurrent l d (d-a) (p m) (Q (p m)) := by
  intro ε he
  have ht := ENNReal.tendsto_ofReal (h.diverges.const_div_atTop 2)
  rw [ENNReal.ofReal_zero] at ht
  have hw := ((tendsto_rpow_atTop (sub_pos.mpr hd)).comp h.diverges).eventually
    (eventually_ge_atTop (2^d))
  obtain ⟨n,hn,hv,hw',hm⟩ := (hf.and_eventually ((ht.eventually
    (ge_mem_nhds he)).and (hw.and (eventually_ge_atTop m)))).exists
  refine ⟨n-m,stage_mono (Real.rpow_le_self_of_one_le (den _) (h.top hs m)) _
    (h.peel hs _ _ ?_)⟩
  rw [Nat.add_sub_of_le hm]
  exact h.terminal ha hd rfl hv hw' hn

end Trace

/-- A point may have many histories. A single frequently cheap one suffices. -/
@[expose] def cheap (l a : ℝ) : Set ℝ :=
  {z | ∃ p T L S, Trace z l p T L ∧ Costs T L S ∧ ∃ᶠ n in atTop, rate T S n < a}

theorem dim_cheap (hl : 1 < l) (ha : 0 ≤ a) : dimH (cheap l a) ≤ ENNReal.ofReal a := by
  apply dimH_le
  intro d hd
  by_contra! h
  obtain ⟨b,hb,hb'⟩ := exists_between ((ENNReal.ofReal_lt_coe_iff ha).mp h)
  obtain ⟨g⟩ := Grid.exists_grid hl (sub_pos.mpr hb)
  let Z := fun q : ℚ => if g.H ≤ Q q then recurrent l b (b-a) q (Q q) else ∅
  have hs : cheap l a ⊆ ⋃ q, Z q := by
    rintro z ⟨p,T,L,S,ht,hS,hf⟩
    obtain ⟨n,hn⟩ := (ht.diverges.eventually (eventually_ge_atTop g.H)).exists
    refine mem_iUnion.mpr ⟨p n,?_⟩
    dsimp only [Z]
    rw [ite_eq_left (show g.H ≤ Q (p n) from hn)]
    exact ht.recurrent_of_low hS ha hb hf n
  have h₀ : μH[d] (⋃ q, Z q) = 0 := by
    apply measure_iUnion_null
    intro q
    dsimp only [Z]
    split
    next hq =>
      exact (hausdorffMeasure_zero_or_top hb' (recurrent l b (b-a) q (Q q))).resolve_right
        (g.finite (ha.trans_lt hb) hq (pos q).le).ne
    simp
  exact ENNReal.zero_ne_top ((measure_mono_null hs h₀).symm.trans hd)

end Sumsets.Spectra.History
