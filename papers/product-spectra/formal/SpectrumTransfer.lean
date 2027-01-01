module

public import SpectrumEvaluate
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! Recover the degree of the dimension from a specialised polynomial in d/(1-d). -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.AllDegrees
open Polynomial Sumsets.Spectra.Three Sumsets.Spectra.Three.Family

variable {d : ℝ}


open IntermediateField

theorem field_eq (hd : d ∈ domain) : ℚ⟮coord d⟯ = ℚ⟮d⟯ := by
  apply le_antisymm <;> rw [adjoin_simple_le_iff]
  · have h := mem_adjoin_simple_self ℚ d
    exact div_mem h (sub_mem (one_mem _) h)
  have h := mem_adjoin_simple_self ℚ (coord d)
  have hv := div_mem h (add_mem (one_mem _) h)
  rwa [recover hd] at hv

theorem transfer (hd : d ∈ domain) {p : ℚ[X]} (hp : Irreducible p)
    (he : aeval (coord d) p = 0) :
    (minpoly ℚ d).natDegree = p.natDegree := by
  have hy : IsIntegral ℚ (coord d) := IsAlgebraic.isIntegral (K := ℚ) ⟨p,hp.ne_zero,he⟩
  have hx : IsIntegral ℚ d := (recover hd) ▸ hy.div (isIntegral_one.add hy)
  rw [← IntermediateField.adjoin.finrank hx,← field_eq hd,
    IntermediateField.adjoin.finrank hy,← minpoly.eq_of_irreducible hp he,
    natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hp.ne_zero))]

theorem rat_eval (q : ℚ) (p : ℚ[X]) :
    ((p.eval q : ℚ) : ℝ) = aeval (q:ℝ) p := by
  simpa [aeval_def] using (eval₂_at_apply (p := p) (algebraMap ℚ ℝ) q).symm

theorem rat_height (n : ℕ) (q : ℚ) (h : (q:ℝ) ∈ domain) :
    ∃ c : ℚ, height n q = c := by
  let y : ℚ := q/(1-q)
  have he : (y:ℝ) = coord q := by simp [y,coord]
  refine ⟨(U n).eval y/(V n).eval y,?_⟩
  rw [Rat.cast_div,rat_eval,rat_eval,he,eval_U h,mul_div_cancel_right₀ _ (eval_V h n).ne']

theorem choose_irreducible (n : ℕ) {l u : ℝ} (hl : l < u) :
    ∃ c : ℚ, (c:ℝ) ∈ Ioo l u ∧ ∀ d ∈ domain, height n d = c →
      (minpoly ℚ d).natDegree = n+1 := by
  obtain ⟨hu,hv,he⟩ := reduced n
  obtain ⟨c,hc,hi,hp⟩ := Pencil.dense (U n) (V n) hu hv (by rw [he]; omega) l u hl
  exact ⟨c,hc, fun _ hd h => (transfer hd hi (eval_root hd h)).trans (hp.trans he)⟩

end Sumsets.Spectra.AllDegrees
