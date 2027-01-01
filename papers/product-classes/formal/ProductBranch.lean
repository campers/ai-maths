module

public import ProductFlow
public import ProductAvoid

/-! Retain the full supply of children in the construction of each factor. -/

public section
noncomputable section
open Set Filter
open scoped Topology
namespace Sumsets.MulGrid
open Sumsets.Sieve Sumsets.Node

variable {z D r ν v R U F G R' U' d : ℝ} {X : Box} {H : Set ℝ}
open MeasureTheory

theorem broaden (h : z ∉ Obstruction r ν) (hz : Control z D) (hX : Good X z D R U)
    (hr : 0 < r) (hv : 1 ≤ ν) (hg : 0 < v) (hgv : v < ν)
    (hf : 2 < F) (hν : ν < F) (hf₁ : F < R) (hf₂ : F < R')
    (hu : 2 < G) (hg' : r < G) (hu₁ : G < U) (hu₂ : G < U') (n : ℕ)
    (hc : IsClosed H) (hnull : volume H = 0)
    (hD : 16 ≤ D) (hν' : 2 ≤ ν) (hd : 0 ≤ d) (hd' : d ≤ 1) (hνd : ν*d < 2) :
    ∃ f : Route, Flow d X f ∧
      ∀ u, Good (f u).1 z D R' U' ∧ Step X (f u).1 z R U v n false ∧
        Disjoint (f u).1.body H := by
  have hl := hX.1
  have hh := rich h hz (show 0 < X.l/4 by positivity) (shift_gap false hl hX.2.1)
    hX.2.2.1 hX.2.2.2 hv hr hf hν hf₁ hu hg' hu₁
  have hb := ready hz hX hv hg hgv hf hf₂ hu hu₂ n false
  have hDp := zero_lt_one.trans_le hz.one
  have hk := keep (c := Shift false X) (l := X.l/4) hl hc hnull
  obtain ⟨P,⟨s,hcard,hs⟩,hy,hgain,hk',hp⟩ := (hh.and_eventually (hb.and
    ((gain hl hDp hνd).and (hk.and (eventually_ge_atTop 1))))).exists
  have hp₀ := zero_lt_one.trans_le hp
  have hm q (hq : q ∈ s) : ∃ i ∈ Region P (Shift false X) (X.l/4),
      (i.2:ℝ)/i.1 = (q:ℝ) := by
    obtain ⟨i,hi,_,_,he⟩ := hs q hq
    exact ⟨i,hi,he⟩
  obtain ⟨t,ht,hcnt,hmiss⟩ := hk' s (by linarith only [hcard]) hm
  have hN : 0 < t.card := by
    exact_mod_cast (show (0:ℝ) < t.card from lt_of_lt_of_le (by positivity) hcnt)
  have hdist (q : ℚ) (x : ℝ) (hx : x ∈ (child P D ν F G (q:ℝ)).body) :
      |x-(q:ℝ)| ≤ 1/(16*P^2) := by
    have he := Real.rpow_le_rpow_of_exponent_le hp hν'
    rw [Real.rpow_two] at he
    change |x-(q:ℝ)| ≤ 2*(half P ν/D) at hx
    refine hx.trans ?_
    rw [show 2*(half P ν/D) = 1/(D*P^ν) by unfold half;ring]
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul hD he (by positivity) hDp.le)
  let Y (i : Fin t.card) := child P D ν F G (loc t i)
  refine ⟨fun u => (Y (chooseDigit hN u),rest hN u),?_,?_⟩
  · apply radix hl hp hd hd' t (Shift false X) (fun q hq => hm q (ht hq)) hcnt hN Y
    · exact fun i => hdist (t.orderEmbOfFin rfl i)
    · intro i
      exact hgain.trans (mul_le_mul_of_nonneg_right hcnt
        (show 0 ≤ (half P ν/D)^d by unfold half; positivity))
  · intro u
    have hq := t.orderEmbOfFin_mem rfl (chooseDigit hN u)
    obtain ⟨i,hi,h₁,h₂,he⟩ := hs _ (ht hq)
    have hn := hy i hi h₁ h₂
    rw [he] at hn
    refine ⟨hn.1,hn.2,Set.disjoint_left.mpr ?_⟩
    intro x hx
    exact hmiss _ hq _ ((hn.2.2.2 _ hx).1) (hdist _ _ hx)

end Sumsets.MulGrid
