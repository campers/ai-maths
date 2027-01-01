module

public import SpectrumVariational
public import BandCost

/-! A rational history has two choices of scale at each step, for the jump and the next start. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.History
open Sumsets.Back MeasureTheory.Measure

variable {d l η A C B X R H Y z : ℝ} {q r : ℚ} {ε : ℝ≥0∞} {n : ℕ}

abbrev Q (q : ℚ) : ℝ := q.den

/-- At a terminal start, charge the diameter of the two-sided approximation interval
to the weight already accumulated. At a step, B lies between Q^l and the next denominator. -/
@[expose] def stage (l d η : ℝ) (ε : ℝ≥0∞) : ℕ → ℚ → ℝ → Set ℝ
  | 0, q, C => {z | ENNReal.ofReal (2*|z-(q:ℝ)|) ≤ ε ∧
      (2*|z-(q:ℝ)|)^d ≤ C/(Q q^2 * Q q^η)}
  | n+1, q, C => {z | ∃ (B : ℝ) (r : ℚ), Q q^l ≤ B ∧ B ≤ Q r ∧
      |(r:ℝ)-(q:ℝ)| ≤ 2/(Q q*B) ∧ z ∈ stage l d η ε n r (C*B/Q q)}

theorem stage_mono (h : C ≤ A) (n : ℕ) : stage l d η ε n q C ⊆ stage l d η ε n q A := by
  induction n generalizing q C A with
  | zero =>
    have hp := pos q
    rw [stage,stage]
    exact fun _ hz => ⟨hz.1,hz.2.trans (div_le_div_of_nonneg_right h (by unfold Q; positivity))⟩
  | succ n ih =>
    rw [stage,stage]
    rintro z ⟨B,r,hb,hr,hg,hh⟩
    have hp : 0 < Q q := pos q
    have hp' := (Real.rpow_pos_of_pos hp l).le.trans hb
    exact ⟨B,r,hb,hr,hg,ih (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right h hp') hp.le) hh⟩

abbrev fee (d : ℝ) (ε : ℝ≥0∞) := OuterMeasure.mkMetric'.pre
  (fun s : Set ℝ => Metric.ediam s ^ d) ε

theorem last (hd : 0 < d) :
    fee d ε (stage l d η ε 0 q C) ≤ ENNReal.ofReal (C/(Q q^2 * Q q^η)) := by
  have he : Metric.ediam (stage l d η ε 0 q C) ≤
      min ε ((ENNReal.ofReal (C/(Q q^2 * Q q^η)))^d⁻¹) := by
    refine Metric.ediam_le fun x hx y hy => ?_
    have hb (z : ℝ) (hz : z ∈ stage l d η ε 0 q C) :
        ENNReal.ofReal (2*|z-(q:ℝ)|) ≤ min ε ((ENNReal.ofReal (C/(Q q^2 * Q q^η)))^d⁻¹) := by
      rw [stage] at hz
      refine le_min hz.1 ((ENNReal.le_rpow_inv_iff hd).mpr ?_)
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hd.le]
      exact ENNReal.ofReal_le_ofReal hz.2
    rw [edist_dist,Real.dist_eq]
    have ht := abs_sub_le x (q:ℝ) y
    rw [abs_sub_comm (q:ℝ) y] at ht
    rcases le_total |x-(q:ℝ)| |y-(q:ℝ)| with h|h
    · exact le_trans (ENNReal.ofReal_le_ofReal (by linarith only [h,ht])) (hb y hy)
    exact le_trans (ENNReal.ofReal_le_ofReal (by linarith only [h,ht])) (hb x hx)
  exact (OuterMeasure.mkMetric'.pre_le (he.trans (min_le_left _ _))).trans
    ((ENNReal.le_rpow_inv_iff hd).mp (he.trans (min_le_right _ _)))

@[expose] def options (q : ℚ) (B X R : ℝ) : Set ℚ :=
  {r | X ≤ Q r ∧ Q r ≤ R*X ∧ |(r:ℝ)-(q:ℝ)| ≤ 2/(Q q*B)}

theorem option_count (hb : Q q ≤ B) (hx : B ≤ X) :
    Count (options q B X R) ((1+4*R^2)*X^2/(Q q*B)) := by
  classical
  have hq : 0 < Q q := pos q
  have hp := hq.trans_le hb
  have hc : Count ((fun r : ℚ => (r:ℝ)) '' options q B X R) ((1+4*R^2)*X^2/(Q q*B)) := by
    refine ((Count.centres (q:ℝ) (L:=R*X) (by positivity : 0 < Q q*B)).restrict ?_).up ?_
    · rintro _ ⟨r,hr,rfl⟩
      exact ⟨hr.2.2,r.num,r.den,r.den_pos,hr.2.1,rep r⟩
    field_simp
    nlinarith only [mul_le_mul (hb.trans hx) hx hp.le (hp.trans_le hx).le]
  obtain ⟨s,he,hs⟩ := hc.size
  have ht := (s.finite_toSet.subset he.symm.subset).of_finite_image Rat.cast_injective.injOn
  refine ⟨ht.toFinset,ht.coe_toFinset.symm.subset,le_trans ?_ hs⟩
  have h₁ : ht.toFinset.image (fun r : ℚ => (r:ℝ)) = s := by
    apply Finset.coe_injective
    rw [Finset.coe_image,ht.coe_toFinset,he]
  rw [← h₁, Finset.card_image_of_injective _ Rat.cast_injective]

end Sumsets.Spectra.History
