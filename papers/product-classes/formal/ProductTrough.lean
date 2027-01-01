module

public import ProductChainRate

/-! Long runs at the desired value make all earlier approximations too weak at the final scale. -/

public section
noncomputable section
open Set Filter
open scoped Topology
namespace Sumsets.MulGrid
open Sumsets.Sieve Sumsets.Node

open Sumsets.Back
open scoped Pointwise

variable {c e p : Node} {g l a x z r s d w : ℝ} {q : ℚ} {G L : ℕ → ℝ} {C : ℕ → Node} {v t X : ℝ}

variable (h : Chain G L C z)
include h

theorem Chain.powers (hl : 1 < l) (hL : ∀ i, l ≤ L i) (m k : ℕ) :
    (C m).Q^(l^k) ≤ (C (m+k)).Q := by
  have hp := (C m).positive
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,Real.rpow_mul hp.le]
    exact (Real.rpow_le_rpow (by positivity) ih (by linarith : 0 ≤ l)).trans
      ((Real.rpow_le_rpow_of_exponent_le (C (m+k)).one (hL _)).trans (h.step _).lo)

theorem Chain.cuts (hr : 2 ≤ r) (hl : 1 < l) (hL : ∀ i, l ≤ L i)
    (hg : ∀ i, G i ≤ L i) (ha : 0 ≤ a)
    (hm : ∀ k m : ℕ, ∃ n ≥ m, ∀ i, n ≤ i → i < n+k → G i + 1 ≤ a * L i + r)
    (v : ℝ) (hv : a < v) :
    ∃ᶠ n in atTop, ∀ i < n, (C i).Q^(G i+1) ≤ (C n).Q^v * (C i).Q^r := by
  have hp := ha.trans_lt hv
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1/v) hl
  apply frequently_atTop.mpr
  intro m
  obtain ⟨n,hn,hg'⟩ := hm k m
  refine ⟨n+k,by omega,?_⟩
  intro i hi
  have hpi := (C i).positive
  by_cases he : i < n
  · have h₁ : (C n).Q ≤ (C (n+k)).Q^v := by
      have hn' := (C n).positive
      apply le_trans _ (Real.rpow_le_rpow (by positivity) (h.powers hl hL n k) hp.le)
      rw [← Real.rpow_mul hn'.le]
      exact Real.self_le_rpow_of_one_le (C n).one ((div_lt_iff₀ hp).mp hk).le
    rw [Real.rpow_add hpi]
    exact mul_le_mul
      (((Real.rpow_le_rpow_of_exponent_le (C i).one (hg i)).trans (h.step i).lo).trans
        ((h.mono.monotone (show i+1 ≤ n from he)).trans h₁))
      (Real.rpow_le_rpow_of_exponent_le (C i).one (by linarith)) (by positivity)
      (Real.rpow_nonneg (C _).positive.le _)
  have hu := hg' i (le_of_not_gt he) hi
  calc
    _ ≤ (C i).Q^(L i*v+r) := by
      apply Real.rpow_le_rpow_of_exponent_le (C i).one
      linarith only [hu,mul_le_mul_of_nonneg_right hv.le
        (show 0 ≤ L i by linarith [hL i])]
    _ ≤ _ := by
      rw [Real.rpow_add hpi,Real.rpow_mul hpi.le]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity)
        ((h.step i).lo.trans (h.mono.monotone (show i+1 ≤ n+k from hi))) hp.le) (by positivity)

theorem Chain.profile (hz : Irrational z) (hr : 2 ≤ r) (hl : 1 < l) (hL : ∀ i, l ≤ L i)
    (hg : ∀ i, G i ≤ L i) (ha : 0 ≤ a)
    (hm : ∀ b : ℝ, 0 < b → b < a → ∀ᶠ i in atTop, b * L i + r ≤ G i + 1)
    (hc : ∀ k m : ℕ, ∃ n ≥ m, ∀ i, n ≤ i → i < n+k → G i + 1 ≤ a * L i + r) :
    uniformOrder z r = a :=
  h.rate hz hr ha (fun i => hl.le.trans (hL i)) hm (h.cuts hr hl hL hg ha hc)

end Sumsets.MulGrid
