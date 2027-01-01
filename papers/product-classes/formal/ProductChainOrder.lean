module

public import ProductChain

/-! Ordinary exponents from the sizes of the prescribed jumps. -/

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

theorem Chain.frequent (hw : ∃ᶠ i in atTop, w ≤ G i + 1) : w ∈ RationalOrders z := by
  intro hfin
  obtain ⟨M,hm⟩ := (Set.Finite.image (fun q : ℚ => (q.den:ℝ)) hfin).bddAbove
  obtain ⟨i,hi,ht⟩ := (hw.and_eventually (h.diverges.eventually (eventually_gt_atTop M))).exists
  obtain ⟨q,hq,hq'⟩ := primitive_den (C i)
  have hh : |z-(q:ℝ)| ≤ 1/(q.den:ℝ)^w := by
    rw [hq,hq']
    exact (h.exact_error i).2.trans (one_div_le_one_div_of_le
      (Real.rpow_pos_of_pos (C i).positive _) (Real.rpow_le_rpow_of_exponent_le (C i).one hi))
  exact ht.not_ge (hq' ▸ hm (show (q.den:ℝ) ∈ _ from ⟨q,hh,rfl⟩))

theorem Chain.upper (hw : 2 ≤ w) (hm : ∀ i, G i + 1 ≤ w) :
    w ∈ upperBounds (RationalOrders z) := by
  intro v hv
  by_contra! hg
  have h₁ := (tendsto_rpow_atTop (sub_pos.mpr hg)).eventually (eventually_gt_atTop 25)
  obtain ⟨M,hM⟩ := eventually_atTop.1 h₁
  obtain ⟨n,hn⟩ := exists_nat_gt M
  obtain ⟨q,hq,hn'⟩ := (show {q : ℚ | |z-(q:ℝ)| ≤ 1/(q.den:ℝ)^v}.Infinite from hv
    ).exists_notMem_finite (finite_near z n)
  change |z-(q:ℝ)| ≤ 1/(q.den:ℝ)^v at hq
  have hp := pos q
  have hq' := Back.den q
  have hb : |z-(q:ℝ)| ≤ 1 := hq.trans
    ((one_div_le_one_div_of_le zero_lt_one (Real.one_le_rpow hq' (by linarith : 0 ≤ v))
    ).trans_eq one_div_one)
  have h₂ := hM q.den (hn.le.trans (Nat.cast_le.mpr
    (le_of_not_gt fun hh => hn' ⟨hb,hh.le⟩)))
  rw [Real.rpow_sub hp,lt_div_iff₀ (by positivity)] at h₂
  have h₃ : 25*(q.den:ℝ)^2 < (q.den:ℝ)^v := by
    rw [← Real.rpow_two]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hq' hw) (by norm_num)) h₂
  obtain ⟨i,hx,hd⟩ := h.identify (hq.trans
    (one_div_le_one_div_of_le (by positivity) h₃.le))
  have h₄ : 20*(q.den:ℝ)^(G i+1) < (q.den:ℝ)^v := by
    apply lt_of_le_of_lt _ h₂
    exact mul_le_mul (by norm_num) (Real.rpow_le_rpow_of_exponent_le hq' (hm i))
      (by positivity) (by norm_num)
  have hh := hq.trans_lt (one_div_lt_one_div_of_lt (by positivity) h₄)
  rw [hx,hd] at hh
  exact (h.exact_error i).1.not_gt hh

theorem Chain.realises (hw : 2 ≤ w) (hm : ∀ i, G i + 1 ≤ w)
    (hf : ∃ᶠ i in atTop, w ≤ G i + 1) : z ∈ Exact w :=
  ⟨h.upper hw hm,fun _ he => he (h.frequent hf)⟩

theorem Chain.liouville (hw : ∀ w : ℝ, ∃ᶠ i in atTop, w ≤ G i + 1) :
    Liouville z := by
  apply (Set.ext_iff.mp infinite_agreement z).mpr
  rintro ⟨b,hb⟩
  exact (lt_add_one b).not_ge (hb (h.frequent (hw _)))

end Sumsets.MulGrid
