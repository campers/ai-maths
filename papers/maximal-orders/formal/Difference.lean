module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section
namespace MaxOrder.Osc
open Finset Real

/-!
## Loss of one derivative under finite differencing

Only the final derivative needs to be monotone. Keeping the derivative data on
closed intervals avoids appeals to extensions through either endpoint.
-/

/-- The derivative of order k lies in [l,u] and is decreasing on [a,b].
Intermediate derivatives have no prescribed sign. -/
def Control (a b l u : ℝ) : ℕ → (ℝ → ℝ) → Prop
  | 0, f => AntitoneOn f (Set.Icc a b) ∧ ∀ x ∈ Set.Icc a b, l ≤ f x ∧ f x ≤ u
  | k+1, f => ∃ g : ℝ → ℝ, (∀ x ∈ Set.Icc a b, HasDerivAt f (g x) x) ∧ Control a b l u k g

def delta (h : ℝ) (f : ℝ → ℝ) (x : ℝ) := f (x+h) - f x

theorem decreasing {a b : ℝ} {f g : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (g x) x)
    (hg : ∀ x ∈ Set.Icc a b, g x ≤ 0) : AntitoneOn f (Set.Icc a b) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
  · exact fun x hx => (hf x hx).continuousAt.continuousWithinAt
  · exact fun x hx => (hf x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [(hf x (interior_subset hx)).deriv]
    exact hg x (interior_subset hx)

theorem delta_derivative {a b c d h : ℝ} {f g : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (g x) x)
    (hh : 0 < h) (ha : a ≤ c) (hb : d+h ≤ b) (x : ℝ) (hx : x ∈ Set.Icc c d) :
    HasDerivAt (delta h f) (delta h g x) x := by
  obtain ⟨h1,h2⟩ := hx
  have hl := hf x ⟨ha.trans h1, by linarith⟩
  have hr := hf (x+h) ⟨by linarith, by linarith⟩
  exact (HasDerivAt.comp_add_const x h hr).sub hl

theorem delta_bounds {a b l u h x : ℝ} {f g : ℝ → ℝ}
    (hf : ∀ y ∈ Set.Icc a b, HasDerivAt f (g y) y)
    (hg : ∀ y ∈ Set.Icc a b, l ≤ g y ∧ g y ≤ u)
    (hh : 0 < h) (ha : a ≤ x) (hb : x+h ≤ b) :
    l * h ≤ delta h f x ∧ delta h f x ≤ u * h := by
  have hin := Set.Icc_subset_Icc ha hb
  obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope f g
    (show x < x + h by linarith)
    (fun y hy => (hf y (hin hy)).continuousAt.continuousWithinAt)
    (fun y hy => hf y (hin (Set.Ioo_subset_Icc_self hy)))
  rw [add_sub_cancel_left] at he
  obtain ⟨h1,h2⟩ := hg z (hin (Set.Ioo_subset_Icc_self hz))
  rw [he, le_div_iff₀ hh] at h1
  rw [he, div_le_iff₀ hh] at h2
  exact ⟨h1,h2⟩

theorem control_delta {a b c d h l u : ℝ} {k : ℕ} {f : ℝ → ℝ}
    (hf : Control a b l u (k+1) f) (hh : 0 < h) (ha : a ≤ c) (hb : d+h ≤ b) :
    Control c d (l*h) (u*h) k (delta h f) := by
  induction k generalizing f with
  | zero =>
    obtain ⟨g, hder, hmono, hg⟩ := hf
    refine ⟨decreasing (delta_derivative hder hh ha hb) ?_, ?_⟩
    · intro x hx
      obtain ⟨hx1, hx2⟩ := hx
      exact sub_nonpos.mpr (hmono ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ (by linarith : x ≤ x+h))
    · intro x hx
      exact delta_bounds hder hg hh (ha.trans hx.1)
        ((add_le_add_left hx.2 _).trans hb)
  | succ k ih =>
    obtain ⟨g, hder, hg⟩ := hf
    exact ⟨delta h g, delta_derivative hder hh ha hb, ih hg⟩

end MaxOrder.Osc
