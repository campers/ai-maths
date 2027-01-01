module

public import SpectrumCharge

/-! A finite cost at every cutoff for all possible lengths of a history. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.History
open Sumsets.Back MeasureTheory.Measure

variable {d l η A C B X R H Y z : ℝ} {q r : ℚ} {ε : ℝ≥0∞} {n : ℕ}

namespace Grid
variable (g : Grid l η)
@[expose] def group (d : ℝ) (ε : ℝ≥0∞) (n : ℕ) (q : ℚ) (C : ℝ) (j k : ℕ) :=
  ⋃ r ∈ options q (g.endAt (Q q) j) (g.nextAt (Q q) j k) g.R,
    stage l d η ε n r (C*(g.R*g.endAt (Q q) j)/Q q)

theorem cover (hc : 0 ≤ C) (hq : g.H ≤ Q q) :
    stage l d η ε (n+1) q C ⊆ ⋃ j, ⋃ k, g.group d ε n q C j k := by
  rw [stage]
  rintro z ⟨B,r,hb,hr,hz,hs⟩
  obtain ⟨j,k,h₁,h₂,h₃,h₄⟩ := g.bin hb hq hr
  have hq' : 0 < Q q := Back.pos q
  have he := hq'.trans_le (g.first hq j)
  refine mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨k,mem_iUnion₂.mpr ⟨r,⟨h₃,h₄,?_⟩,?_⟩⟩⟩
  · exact hz.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left h₁ hq'.le))
  exact stage_mono (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ hc) hq'.le) _ hs

theorem group_bound (μ : OuterMeasure ℝ) (hc : 0 ≤ C) (hq : g.H ≤ Q q)
    (ih : ∀ r : ℚ, g.H ≤ Q r → ∀ C' : ℝ, 0 ≤ C' →
      μ (stage l d η ε n r C') ≤ ENNReal.ofReal ((1/2)^n*(C'/(Q r^2*Q r^η)))) (j k : ℕ) :
    μ (g.group d ε n q C j k) ≤ ENNReal.ofReal
      ((1/2)^(j+1)*((1/2)^(k+1)*((1/2)^(n+1)*(C/(Q q^2*Q q^η))))) := by
  let B := g.endAt (Q q) j
  let X := g.nextAt (Q q) j k
  have hq' : 0 < Q q := Back.pos q
  have h₁ : Q q ≤ B := g.first hq j
  have h₂ : B ≤ X := g.second hq j k
  have hR := zero_lt_one.trans g.step
  have hb := hq'.trans_le h₁
  have hx := hb.trans_le h₂
  let A := C*(g.R*B)/Q q
  have ha : 0 ≤ A := by unfold A; positivity
  obtain ⟨F,hF,hcount⟩ := (option_count (R:=g.R) h₁ h₂).size
  have h r (hr : r ∈ F) : μ (stage l d η ε n r A) ≤
      ENNReal.ofReal ((1/2)^n*(A/(X^2*X^η))) := by
    have hm := (show r ∈ options q B X g.R from hF ▸ (show r ∈ (F:Set ℚ) from hr)).1
    apply le_trans (ih r (hq.trans (h₁.trans (h₂.trans hm))) A ha)
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact div_le_div_of_nonneg_left ha (by positivity)
      (mul_le_mul (pow_le_pow_left₀ hx.le hm 2) (Real.rpow_le_rpow hx.le hm g.pos.le)
        (by positivity) (sq_nonneg _))
  change μ (⋃ r ∈ options q B X g.R, stage l d η ε n r A) ≤ _
  rw [← hF]
  apply (measure_biUnion_finset_le F (fun r => stage l d η ε n r A)).trans
  apply le_trans (Finset.sum_le_sum h)
  rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hcount (by positivity)).trans
    (g.charge hq j k rfl rfl hc n))

theorem sum_one (C : ℝ) :
    ∑' j : ℕ, ENNReal.ofReal ((1/2)^(j+1)*C) = ENNReal.ofReal C := by
  have hh (j : ℕ) : ENNReal.ofReal ((1/2)^(j+1)*C) =
      (2⁻¹:ℝ≥0∞)^j * 2⁻¹ * ENNReal.ofReal C := by
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by norm_num),one_div,
      ENNReal.ofReal_inv_of_pos (by norm_num),ENNReal.ofReal_ofNat,pow_succ]
  simp_rw [hh]
  rw [ENNReal.tsum_mul_right,ENNReal.tsum_mul_right,ENNReal.tsum_geometric_two,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_mul]

theorem all_stages (hd : 0 < d) (hq : g.H ≤ Q q) (hc : 0 ≤ C) (n : ℕ) :
    fee d ε (stage l d η ε n q C) ≤ ENNReal.ofReal ((1/2)^n*(C/(Q q^2*Q q^η))) := by
  have hp : 0 < Q q := Back.pos q
  induction n generalizing q C with
  | zero => simpa using last (l:=l) (q:=q) (C:=C) (η:=η) (ε:=ε) hd
  | succ n ih =>
    apply (measure_mono (g.cover hc hq)).trans
    apply (measure_iUnion_le _).trans
    apply le_trans _ (sum_one _).le
    apply tsum_le_tsum
    intro j
    apply (measure_iUnion_le _).trans
    apply le_trans _ (sum_one _).le
    apply tsum_le_tsum
    intro k
    simpa only [mul_left_comm ((1/2:ℝ)^(k+1)) ((1/2:ℝ)^(j+1))] using
      g.group_bound (d:=d) (ε:=ε) (n:=n) (fee d ε) hc hq
        (fun r hr A ha => ih hr ha (Back.pos r)) j k

end Grid
end Sumsets.Spectra.History
