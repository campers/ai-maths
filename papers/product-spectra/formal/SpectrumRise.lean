module

public import SpectrumTransition

/-! Choose the next ratio by inverting the present cost. Each such step reduces the cost by a fixed amount. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Duo

variable {W x y a b u v r t d g s : ℝ}

open Relation
namespace Room
variable (h : Room W x y a b d u) {p q : State}
local notation "t₀" => turn x y a b
local notation "G₀" => visitCost W x y a b
local notation "τ₀" => inverse x a (visitCost W x y a b)
local notation "c₀" => history W x y a b
local notation "K₀" => finalCost W x y a b
local notation "T₀" => down W x y a b
local notation "E₀" => Edge W x y a b d
include h

theorem finish (hg : Good b p) (hs : p.S ≤ cost x a W+u) :
    ∃ q, Path.Move E₀ p q ∧ Good b q ∧ q.S ≤ cost x a W+u ∧ q.J = W := by
  have ht : W ∈ Icc t₀ W := ⟨h.ok.turn_le,le_rfl⟩
  refine ⟨go x y a W p,⟨p,.refl,ht,h.safe h.ok.tau_le le_rfl hs,rfl⟩,h.keeps hg ht,?_,rfl⟩
  exact (h.contract ht.1 hs).trans
    (by linarith only [mul_lt_mul_of_pos_right h.ok.ratio₀ h.slack])

theorem ramp (hg : Good b p) (hs : p.S ≤ G₀+u) (hl : cost x a W+u < p.S) :
    ∃ q, E₀ p q ∧ Good b q ∧ q.S ≤ p.S-(1-a/(t₀-x))*u := by
  let g := p.S-u
  have h₁ : g ≤ G₀ := by unfold g; linarith
  have h₂ : cost x a W ≤ g := by unfold g; linarith
  have h₃ := (h.ok.lower h.ok.turn_le).trans_le h₂
  let t := inverse x a g
  have ht : τ₀ ≤ t := (h.ok.position h₃ h.ok.tau_ge).2.mpr
    (h₁.trans_eq h.ok.tau_eq.symm)
  have hu : t ≤ W := (h.ok.position h₃ h.ok.turn_le).1.mpr h₂
  have he : cost x a t = g := h.ok.inversion h₃ (h₁.trans h.ok.g_upper)
  have hv : p.S ≤ cost x a t+u := by rw [he]; unfold g; linarith
  have hr : t ∈ Icc t₀ W := ⟨h.ok.tau_ge.trans ht,hu⟩
  refine ⟨go x y a t p,⟨hr,h.safe ht hu hv,rfl⟩,h.keeps hg hr,?_⟩
  apply le_trans (h.contract hr.1 hv)
  rw [he]
  unfold g
  linarith

theorem rise (hg : Good b p) (hs : p.S ≤ G₀+u) :
    ∃ q, Path.Move E₀ p q ∧ Good b q ∧ q.S ≤ cost x a W+u ∧ q.J = W := by
  let δ := (1-a/(t₀-x))*u
  have hp : 0 < δ := mul_pos (sub_pos.mpr h.ok.ratio₀) h.slack
  obtain ⟨n,hn⟩ := exists_nat_gt ((p.S-(cost x a W+u))/δ)
  rw [div_lt_iff₀ hp] at hn
  induction n generalizing p with
  | zero =>
    push_cast at hn
    exact h.finish hg (by linarith)
  | succ n ih =>
    rcases le_or_gt p.S (cost x a W+u) with he|he
    · exact h.finish hg he
    obtain ⟨q,hq,hg',he'⟩ := h.ramp hg hs he
    change q.S ≤ p.S-δ at he'
    push_cast at hn
    obtain ⟨v,hv,hv'⟩ := ih hg' (by linarith only [hs,hp,he']) (by linarith only [hn,he'])
    exact ⟨v,hv.head hq,hv'⟩

end Room
end Sumsets.Spectra.Duo
