module

public import SpectrumPolynomials
public import SpectrumBands

/-! The spectrum alternates along an affine line arbitrarily close to the endpoint. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Bands
open Sumsets.Spectra.Many

open Polynomial

def line (i : Fin 3) : Polynomial ℝ :=
  if i = 0 then C (2/3) else if i = 1 then X*C (1/2) else X*C (1/3)

theorem meets (c : ℝ) :
    (fun i => (line i).eval c) ∈ region ↔ (triple c).Nonempty := by
  simp only [region,triple,mem_ofPred_eq,Set.Nonempty]
  norm_num [line]
  simp [div_eq_mul_inv,mul_comm]

theorem converges {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => 1/(a*3^n)) atTop (𝓝[>] (0:ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,Eventually.of_forall fun _ => show 0 < _ from by positivity⟩
  have hh := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 3)).const_mul_atTop ha
  simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hh

theorem nonsemialgebraic : ¬ Semialgebraic region := by
  intro h
  rcases fixed_set h line with hp|hn
  · obtain ⟨k,hk,hh⟩ := ((eventually_ge_atTop 1).and
      ((converges (show (0:ℝ) < 2 by norm_num)).eventually hp)).exists
    have hl := low hk
    exact (separated k hk).2.2 (2*3^k) (by linarith only [hl])
      (by rw [pow_succ]; linarith only [hl]) |>.2 ((meets _).mp hh)
  obtain ⟨k,hk,hh⟩ := ((eventually_ge_atTop 1).and ((converges one_pos).eventually hn)).exists
  rw [one_mul] at hh
  exact hh ((meets _).mpr (power hk))

theorem gaps : Gaps := ⟨section_formula,separated,nonsemialgebraic⟩

end Sumsets.Spectra.Bands
