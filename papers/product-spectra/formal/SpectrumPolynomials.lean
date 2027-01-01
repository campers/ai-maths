module

public import SpectrumSemiQuestion

/-! A direct test for finite Boolean combinations on a polynomial curve. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Bands
open Sumsets.Spectra.Many


open Polynomial

/-- Every polynomial inequality has constant truth value immediately to the right of zero. -/
theorem fixed_sign (p : Polynomial ℝ) :
    (∀ᶠ c in 𝓝[>] (0:ℝ), 0 ≤ p.eval c) ∨ (∀ᶠ c in 𝓝[>] (0:ℝ), ¬ 0 ≤ p.eval c) := by
  by_cases hp : p = 0
  · exact Or.inl (Eventually.of_forall fun c => by simp [hp])
  obtain ⟨q,hq,h⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp 0
  rw [map_zero,sub_zero,X_dvd_iff,coeff_zero_eq_eval_zero] at h
  rw [map_zero,sub_zero] at hq
  have ht : Tendsto (fun c => q.eval c) (𝓝[>] (0:ℝ)) (𝓝 (q.eval 0)) :=
    q.continuous.continuousWithinAt
  rcases lt_or_gt_of_ne h with hq'|hq'
  · right
    filter_upwards [self_mem_nhdsWithin,ht.eventually (gt_mem_nhds hq')] with c hc he
    rw [hq,eval_mul,eval_pow,eval_X]
    exact (mul_neg_of_pos_of_neg (pow_pos (show 0 < c from hc) _) he).not_ge
  left
  filter_upwards [self_mem_nhdsWithin,ht.eventually (lt_mem_nhds hq')] with c hc he
  rw [hq,eval_mul,eval_pow,eval_X]
  exact (mul_pos (pow_pos (show 0 < c from hc) _) he).le

variable {ι : Type}

theorem compose (R : ι → Polynomial ℝ) (p : MvPolynomial ι ℝ) :
    ∃ q : Polynomial ℝ, ∀ x, MvPolynomial.eval (fun i => (R i).eval x) p = q.eval x := by
  induction p using MvPolynomial.induction_on with
  | C r => exact ⟨C r,fun _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨f,hf⟩ := hp
    obtain ⟨g,hg⟩ := hq
    exact ⟨f+g,fun x => by rw [map_add,hf,hg,eval_add]⟩
  | mul_X p n hp =>
    obtain ⟨f,hf⟩ := hp
    exact ⟨f*R n,fun x => by rw [map_mul,hf,MvPolynomial.eval_X,eval_mul]⟩

theorem fixed_set {S : Set (ι → ℝ)} (h : Semialgebraic S) (R : ι → Polynomial ℝ) :
    (∀ᶠ c in 𝓝[>] (0:ℝ), (fun i => (R i).eval c) ∈ S) ∨
    (∀ᶠ c in 𝓝[>] (0:ℝ), (fun i => (R i).eval c) ∉ S) := by
  induction h with
  | atom p =>
    obtain ⟨q,hq⟩ := compose R p
    simpa only [mem_ofPred_eq,hq] using fixed_sign q
  | inter _ _ ih hj =>
    rcases ih with h|h
    · rcases hj with g|g
      · exact Or.inl (h.and g)
      exact Or.inr (g.mono fun _ hg he => hg he.2)
    exact Or.inr (h.mono fun _ hg he => hg he.1)
  | compl _ ih => simpa only [mem_compl_iff,not_not] using ih.symm

end Sumsets.Spectra.Bands
