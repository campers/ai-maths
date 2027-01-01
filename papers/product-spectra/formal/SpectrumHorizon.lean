module

public import SpectrumCover
public import SpectrumRatios

/-! The cover applies to histories of arbitrary finite length and at every positive cutoff. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.History
open Sumsets.Back MeasureTheory.Measure

variable {d l η A C B X R H Y z : ℝ} {q r : ℚ} {ε : ℝ≥0∞} {n : ℕ}

/-- Each cutoff can be met at some depth. -/
@[expose] def recurrent (l d η : ℝ) (q : ℚ) (C : ℝ) : Set ℝ :=
  {z | ∀ ε : ℝ≥0∞, 0 < ε → ∃ n, z ∈ stage l d η ε n q C}

theorem Grid.finite (g : Grid l η) (hd : 0 < d) (hq : g.H ≤ Q q) (hc : 0 ≤ C) :
    μH[d] (recurrent l d η q C) < ∞ := by
  apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r:=2*(C/(Q q^2*Q q^η))))
  rw [← Measure.toOuterMeasure_apply,hausdorffMeasure,Measure.mkMetric_toOuterMeasure]
  simp only [OuterMeasure.mkMetric,OuterMeasure.mkMetric',OuterMeasure.iSup_apply]
  refine iSup₂_le fun ε he => ?_
  have hs : recurrent l d η q C ⊆ ⋃ n, stage l d η ε n q C :=
    fun _ hz => mem_iUnion.mpr (hz ε he)
  apply (measure_mono hs).trans
  apply (measure_iUnion_le _).trans
  apply le_trans (tsum_le_tsum fun n => g.all_stages (ε:=ε) hd hq hc n)
  have h (n : ℕ) : ENNReal.ofReal ((1/2)^n*(C/(Q q^2*Q q^η))) =
      (2⁻¹:ℝ≥0∞)^n * ENNReal.ofReal (C/(Q q^2*Q q^η)) := by
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by norm_num),one_div,
      ENNReal.ofReal_inv_of_pos (by norm_num),ENNReal.ofReal_ofNat]
  simp_rw [h]
  rw [ENNReal.tsum_mul_right,ENNReal.tsum_geometric_two,
    ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat]

/-- The denominator times are exact. The claimed precision may be one-sided. -/
structure Trace (z l : ℝ) (q : ℕ → ℚ) (T L : ℕ → ℝ) : Prop where
  low : 1 < l
  rates : ∀ n, l ≤ T n ∧ T n ≤ L n
  growth : ∀ n, Q (q n)^(L n) = Q (q (n+1))
  diverges : Tendsto (fun n => Q (q n)) atTop atTop
  hit : ∀ n, |z-(q n:ℝ)| ≤ 1/Q (q n)^(T n+1)

namespace Trace
variable {T L S : ℕ → ℝ} {p : ℕ → ℚ} (h : Trace z l p T L)
include h

theorem transfer (i : ℕ) :
    Q (p i)^l ≤ Q (p i)^(T i) ∧ Q (p i)^(T i) ≤ Q (p (i+1)) ∧
    |(p (i+1):ℝ)-(p i:ℝ)| ≤ 2/(Q (p i)*Q (p i)^(T i)) := by
  have hp : 0 < Q (p i) := pos _
  have h₁ := Real.rpow_le_rpow_of_exponent_le (den (p i)) (h.rates i).1
  have h₂ := (Real.rpow_le_rpow_of_exponent_le (den (p i)) (h.rates i).2).trans_eq
    (h.growth i)
  refine ⟨h₁,h₂,?_⟩
  have h₃ := (Real.self_le_rpow_of_one_le (den (p i)) h.low.le).trans (h₁.trans h₂)
  have h₄ : Q (p i)*Q (p i)^(T i) ≤ Q (p (i+1))^(T (i+1)+1) := by
    apply le_trans (mul_le_mul h₃ h₂ (by positivity) (pos _).le)
    rw [← sq,← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le (den _) (by linarith only [h.low,(h.rates (i+1)).1])
  have h₅ := (h.hit (i+1)).trans (one_div_le_one_div_of_le (by positivity) h₄)
  have h₆ := h.hit i
  rw [Real.rpow_add_one hp.ne',mul_comm] at h₆
  have hh := abs_sub_le (p (i+1):ℝ) z (p i:ℝ)
  rw [abs_sub_comm _ z] at hh
  exact hh.trans ((add_le_add h₅ h₆).trans_eq (by ring))

theorem peel (hs : Costs T L S) (m k : ℕ)
    (he : z ∈ stage l d η ε 0 (p (m+k)) (Q (p (m+k))^S (m+k))) :
    z ∈ stage l d η ε k (p m) (Q (p m)^S m) := by
  induction k generalizing m with
  | zero => exact he
  | succ k ih =>
    have hp : 0 < Q (p m) := pos _
    obtain ⟨h₁,h₂,h₃⟩ := h.transfer m
    rw [stage]
    refine ⟨_,_,h₁,h₂,h₃,?_⟩
    rw [← Real.rpow_add hp,← Real.rpow_sub_one hp.ne',← hs.2,mul_comm (S (m+1)),
      Real.rpow_mul hp.le,h.growth]
    exact ih (m+1) (by rwa [show m+1+k = m+(k+1) by omega])

end Trace
end Sumsets.Spectra.History
