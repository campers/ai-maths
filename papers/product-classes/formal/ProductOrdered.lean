module

public import ProductAlignment
public import ProductChordQuestion

/-! Interpolation holds when the two witnessing denominators are in increasing order. -/

public section
noncomputable section
open Set Filter
open scoped Topology
namespace Sumsets.MulGrid
open Sumsets.Sieve Sumsets.Node

open Sumsets.Back
open scoped Pointwise

variable {c e p : Node} {g l a x z r s d w : ℝ} {q : ℚ} {p : ℚ} {b t u v T X : ℝ}


theorem join_ordered (hs : r < s) (ht : s < t) (hx : 1 ≤ X) (hu : X ≤ T) (hd : 0 < d)
    (he : d*(t-r) = a*(t-s)+b*(s-r)) (h₁ : Link z r a T p) (h₂ : Link z t b T q)
    (hpq : (p.den:ℝ) ≤ q.den) (hq : (q.den:ℝ) < X) : ∃ m, Link z s d X m := by
  have hT := zero_lt_one.trans_le (hx.trans hu)
  have hX := zero_lt_one.trans_le hx
  have hp := pos p
  have hq' := pos q
  have hi := Real.rpow_le_rpow hX.le hu hd.le
  by_cases hl : T^d * (p.den:ℝ)^s ≤ T^a * (p.den:ℝ)^r
  · exact ⟨p,hpq.trans_lt hq,h₁.2.trans (one_div_le_one_div_of_le (by positivity)
      ((mul_le_mul_of_nonneg_right hi (by positivity)).trans hl))⟩
  refine ⟨q,hq,h₂.2.trans (one_div_le_one_div_of_le (by positivity)
    ((mul_le_mul_of_nonneg_right hi (by positivity)).trans ?_))⟩
  have h₃ : T^(a-d) < (p.den:ℝ)^(s-r) := by
    rw [Real.rpow_sub hT,Real.rpow_sub hp,div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith only [lt_of_not_ge hl]
  have h₄ := Real.rpow_le_rpow (Real.rpow_pos_of_pos hT (a-d)).le
    (h₃.le.trans (Real.rpow_le_rpow hp.le hpq (sub_nonneg.mpr hs.le)))
    (sub_nonneg.mpr ht.le)
  rw [← Real.rpow_mul hT.le,← Real.rpow_mul hq'.le,
    show (a-d)*(t-s)=(d-b)*(s-r) by linarith only [he],mul_comm (s-r),
    Real.rpow_mul hT.le,Real.rpow_mul hq'.le] at h₄
  have h₅ : T^(d-b) ≤ (q.den:ℝ)^(t-s) := by
    by_contra! hh
    exact h₄.not_gt (Real.rpow_lt_rpow (by positivity) hh (sub_pos.mpr hs))
  rw [Real.rpow_sub hT,Real.rpow_sub hq',div_le_div_iff₀ (by positivity) (by positivity)]
    at h₅
  linarith only [h₅]

theorem reverse_cost (hpq : (q.den:ℝ) < p.den)
    (h : |z-(p:ℝ)| ≤ 1/(4*(p.den:ℝ)^2)) (h₂ : Link z t b X q) (hx : 1 ≤ X) (hb : 0 < b) :
    X^b * (q.den:ℝ)^(t-1) ≤ 2*(p.den:ℝ) := by
  have hq := pos q
  have hp := pos p
  have h₁ : Link z t 0 p.den q := by
    refine ⟨hpq,h₂.2.trans (one_div_le_one_div_of_le (by positivity) ?_)⟩
    rw [Real.rpow_zero]
    exact mul_le_mul_of_nonneg_right (Real.one_le_rpow hx hb.le) (by positivity)
  have hx' := zero_lt_one.trans_le hx
  have h₃ := (parent h₁ le_rfl h).1.trans h₂.2
  rw [Real.rpow_sub hq,Real.rpow_one]
  field_simp at h₃ ⊢
  linarith only [h₃]


theorem reverse_bound (hr : 2 ≤ r) (ht : 2 ≤ t) (hx : 1 ≤ X)
    (hpq : (q.den:ℝ) < p.den) (hp : |z-(p:ℝ)| ≤ 1/(4*(p.den:ℝ)^2))
    (h₂ : Link z t b X q) (hb : 0 < b) (hq : X^v ≤ (q.den:ℝ))
    (hm : (p.den:ℝ)^(r-1) ≤ 2*X^(1-a)) :
    X^((b+v*(t-1))*(r-1) - (1-a)) ≤ (2:ℝ)^(r-1)*2 := by
  have hX := zero_lt_one.trans_le hx
  have h₁ := reverse_cost hpq hp h₂ hx hb
  have hu : X^(b+v*(t-1)) ≤ 2*(p.den:ℝ) := by
    rw [Real.rpow_add hX,Real.rpow_mul hX.le]
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hq
      (by linarith : 0 ≤ t-1)) (by positivity)).trans h₁
  have h₃ := Real.rpow_le_rpow (by positivity) hu (by linarith : 0 ≤ r-1)
  rw [Real.mul_rpow (by norm_num) (by positivity)] at h₃
  rw [Real.rpow_sub hX,div_le_iff₀ (by positivity),Real.rpow_mul hX.le,mul_assoc]
  exact h₃.trans (mul_le_mul_of_nonneg_left hm (by positivity))

theorem ordered_links (hz : Irrational z) (hr : 2 ≤ r) (hs : r < s) (ht : s < t)
    (ha : 0 < a) (hb : 0 < b) (h₁ : Linked z r a) (h₂ : Linked z t b)
    (hf : ∀ᶠ X : ℝ in atTop, ∀ q, Link z t b X q → X^v ≤ (q.den:ℝ))
    (hu : 1-a < (b+v*(t-1))*(r-1)) (hd : 0 < d)
    (he : d*(t-r) = a*(t-s)+b*(s-r)) : Linked z s d := by
  have h₃ := (tendsto_rpow_atTop (sub_pos.mpr hu)).eventually
    (eventually_gt_atTop ((2:ℝ)^(r-1)*2))
  have h₄ := (tendsto_rpow_atTop ha).eventually (eventually_ge_atTop 4)
  have h₅ := (tendsto_rpow_atTop hb).eventually (eventually_ge_atTop 4)
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((show ∀ᶠ X : ℝ in atTop, ∃ p, Link z r a X p from h₁).and
    ((show ∀ᶠ X : ℝ in atTop, ∃ q, Link z t b X q from h₂).and
      (hf.and (h₃.and (h₄.and h₅)))))
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 1] with X hn hx
  obtain ⟨m,hm,hc,hm'⟩ := first_close hr ha hz h₁ X
  obtain ⟨⟨p,hp⟩,⟨q,hq⟩,hF,hg,hr',ht'⟩ := hN m.den (hn.trans hm)
  have ht₂ : 2 ≤ t := by linarith
  have hpq : (p.den:ℝ) ≤ q.den := by
    by_contra! hg'
    exact hg.not_ge (reverse_bound hr ht₂ (hx.trans hm) hg' (close hr' hr hp)
      hq hb (hF _ hq) (low_denominator hp hc))
  exact join_ordered hs ht hx hm hd he hp hq hpq (hm' q hq.1 (close ht' ht₂ hq))

end Sumsets.MulGrid
