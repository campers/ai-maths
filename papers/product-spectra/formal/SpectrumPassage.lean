module

public import SpectrumDrop

/-! Alternate visits near the optimal cost at W with descents of increasing accuracy. -/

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

theorem itinerary :
    ∃ F : ℕ → State, (∀ n, E₀ (F n) (F (n+1))) ∧ (∀ n, Good b (F n)) ∧
      High (fun n => (F (n+1)).J) W ∧ Low (fun n => (F n).V) b := by
  let P (n : ℕ) (p : State) :=
    Good b p ∧ if n%2 = 0 then p.S ≤ cost x a W+u ∧ p.J = W
      else p.S ≤ G₀+u ∧ p.V ≤ b+1/((n:ℝ)+1)
  have hs : P 0 ⟨cost x a W,b,W⟩ :=
    ⟨h.start,by rw [ite_eq_left (by decide : 0%2 = 0)];exact ⟨le_add_of_nonneg_right h.slack.le,rfl⟩⟩
  have step n p (hp : P n p) : ∃ q, Path.Move E₀ p q ∧ P (n+1) q := by
    obtain ⟨hg,hh⟩ := hp
    by_cases he : n%2 = 0
    · rw [ite_eq_left he] at hh
      obtain ⟨q,hq,hg',hh'⟩ := h.descent
        (show 0 < 1/(((n+1:ℕ):ℝ)+1) by positivity) hg hh.1
      refine ⟨q,hq,hg',?_⟩
      rwa [ite_eq_right (by omega : ¬(n+1)%2 = 0)]
    rw [ite_eq_right he] at hh
    obtain ⟨q,hq,hg',hh'⟩ := h.rise hg hh.1
    refine ⟨q,hq,hg',?_⟩
    rwa [ite_eq_left (by omega : (n+1)%2 = 0)]
  obtain ⟨F,h₀,h₁,h₂⟩ := Path.itinerary P hs step
  have hg n : Good b (F n) := by
    induction n with
    | zero => rw [h₀];exact h.start
    | succ n ih =>
      exact (h₁ n).2.2.symm ▸ h.keeps ih (h₁ n).1
  refine ⟨F,h₁,hg,⟨?_,?_⟩,?_,?_⟩
  · exact fun r hr => Eventually.of_forall fun n => (h₁ n).1.2.trans hr.le
  · intro r hr
    apply frequently_atTop.mpr
    intro k
    obtain ⟨j,hj,_,he⟩ := h₂ (2*k+2)
    rw [ite_eq_left (by omega : (2*k+2)%2 = 0)] at he
    cases j with
    | zero => omega
    | succ j => exact ⟨j,by omega,hr.trans_eq he.2.symm⟩
  · exact fun r hr => Eventually.of_forall fun n => hr.le.trans (hg n).2.1
  intro r hr
  apply frequently_atTop.mpr
  intro k
  obtain ⟨m,hm⟩ := exists_nat_gt (1/(r-b))
  obtain ⟨j,hj,_,he⟩ := h₂ (2*(k+m)+1)
  rw [ite_eq_right (by omega : ¬(2*(k+m)+1)%2 = 0)] at he
  refine ⟨j,by omega,lt_of_le_of_lt he.2 ?_⟩
  apply add_lt_of_lt_sub_left
  apply (div_lt_iff₀ (by positivity)).mpr
  have hp : (m:ℝ) ≤ ((2*(k+m)+1:ℕ):ℝ) := by exact_mod_cast (show m ≤ 2*(k+m)+1 by omega)
  exact ((div_lt_iff₀ (sub_pos.mpr hr)).mp hm).trans_le (by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hp.trans (le_add_of_nonneg_right zero_le_one))
      (sub_pos.mpr hr).le)

end Room
end Sumsets.Spectra.Duo
