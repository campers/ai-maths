module

public import ProductChainOrder

/-! A lower bound at every scale and an upper bound at a sequence of scales. -/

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

theorem Chain.links (hd : 0 < d) (ha : d < a) (hl : ∀ i, 1 ≤ L i)
    (hm : ∀ᶠ i in atTop, a * L i + r ≤ G i + 1) :
    Linked z r d := by
  have hf := ((tendsto_rpow_atTop (sub_pos.mpr ha)).comp h.diverges).eventually
    (eventually_ge_atTop ((10:ℝ)^d))
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hm.and hf)
  filter_upwards [eventually_gt_atTop (C N).Q] with X hx
  obtain ⟨i,hi,ht⟩ := h.before ((C N).one.trans_lt hx)
  have hn : N ≤ i := le_of_not_gt fun hh =>
    hx.not_ge (ht.trans (h.mono.monotone (show i+1 ≤ N from hh)))
  obtain ⟨hg,h₁⟩ := hN i hn
  obtain ⟨q,hq,hq'⟩ := primitive_den (C i)
  have hp := (C i).positive
  refine ⟨q,?_,?_⟩
  · rwa [hq']
  rw [hq,hq']
  have hu : 0 < X := hp.trans hi
  refine (h.exact_error i).2.trans (one_div_le_one_div_of_le (by positivity) ?_)
  calc
    X^d * (C i).Q^r ≤ (10*(C i).Q^(L i))^d * (C i).Q^r :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hu.le
        (ht.trans (h.step i).hi) hd.le) (by positivity)
    _ ≤ (C i).Q^(a-d) * ((C i).Q^(L i))^d * (C i).Q^r := by
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ (by positivity))
        (by positivity)
    _ ≤ _ := by
      rw [← Real.rpow_mul hp.le,← Real.rpow_add hp,← Real.rpow_add hp]
      exact Real.rpow_le_rpow_of_exponent_le (C i).one (by
        linarith only [hg,mul_le_mul_of_nonneg_left (hl i) (sub_pos.mpr ha).le])

theorem Chain.obstructs (hr : 2 ≤ r) (ha : 0 ≤ a) (hd : a < d)
    (hm : ∀ e : ℝ, a < e → ∃ᶠ n in atTop, ∀ i < n,
      (C i).Q^(G i+1) ≤ (C n).Q^e * (C i).Q^r) : ¬ Linked z r d := by
  intro hs
  obtain ⟨e,he,he'⟩ := exists_between hd
  have h₁ := ((tendsto_rpow_atTop (sub_pos.mpr he')).comp h.diverges).eventually
    (eventually_gt_atTop 25)
  obtain ⟨n,hn,⟨q,hq,hq'⟩,hn'⟩ :=
    ((hm e he).and_eventually ((h.diverges.eventually hs).and h₁)).exists
  have hp := (C n).positive
  change 25 < (C n).Q^(d-e) at hn'
  rw [Real.rpow_sub hp,lt_div_iff₀ (by positivity)] at hn'
  have h₂ : 25 ≤ (C n).Q^d :=
    (le_mul_of_one_le_right (by norm_num) (Real.one_le_rpow (C n).one (ha.trans he.le))
      ).trans hn'.le
  have hq₀ := pos q
  have h₃ : 25*(q.den:ℝ)^2 ≤ (C n).Q^d * (q.den:ℝ)^r := by
    rw [← Real.rpow_two]
    exact mul_le_mul h₂ (Real.rpow_le_rpow_of_exponent_le (Back.den q) hr)
      (by positivity) (by positivity)
  obtain ⟨i,hx,hb⟩ := h.identify (hq'.trans (one_div_le_one_div_of_le (by positivity) h₃))
  rw [hb] at hq
  rw [hx,hb] at hq'
  have hi := hn i (h.mono.lt_iff_lt.mp hq)
  have hpi := (C i).positive
  have h₄ : 20*(C i).Q^(G i+1) < (C n).Q^d * (C i).Q^r := by
    calc
      _ ≤ 20*((C n).Q^e * (C i).Q^r) := by gcongr
      _ < _ := by
        rw [← mul_assoc]
        apply mul_lt_mul_of_pos_right _ (by positivity)
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) hn'
  exact (h.exact_error i).1.not_gt (hq'.trans_lt (one_div_lt_one_div_of_lt (by positivity) h₄))

theorem Chain.rate (hz : Irrational z) (hr : 2 ≤ r) (ha : 0 ≤ a)
    (hl : ∀ i, 1 ≤ L i) (hm : ∀ b : ℝ, 0 < b → b < a →
      ∀ᶠ i in atTop, b * L i + r ≤ G i + 1)
    (hc : ∀ e : ℝ, a < e → ∃ᶠ n in atTop, ∀ i < n,
      (C i).Q^(G i+1) ≤ (C n).Q^e * (C i).Q^r) :
    uniformOrder z r = a := by
  obtain ⟨hu,hn,_⟩ := uniform_lub hz hr
  apply le_antisymm
  · apply hu.2
    rintro d (rfl|⟨_,hd⟩)
    · exact ha
    exact le_of_not_gt fun he => h.obstructs hr ha he hc hd
  by_contra! hh
  obtain ⟨d,hd,hd'⟩ := exists_between hh
  have hp := hn.trans_lt hd
  obtain ⟨b,hb,hb'⟩ := exists_between hd'
  exact hd.not_ge (hu.1 (Or.inr ⟨hp,h.links hp hb hl (hm b (hp.trans hb) hb')⟩))

end Sumsets.MulGrid
