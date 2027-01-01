module

public import SpectrumScreen

/-! One rational jump and its gap. A surviving child encodes the next starting denominator. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Cut
open Sumsets.Back Sumsets.Node Sumsets.MulGrid

variable {a X Y R B η z u v : ℝ} {q : ℚ} {c e : Node}

structure Leg (c e : Node) (T L D : ℝ) : Prop where
  grow : c.Q + 1 ≤ e.Q
  lo : c.Q^L ≤ e.Q
  hi : e.Q ≤ D*c.Q^L
  nest : e.band 2 ⊆ c.band 2
  precision : ∀ z ∈ e.band 2, 1/(1000000000*c.Q^(T+1)) ≤ |z-c.x| ∧
    |z-c.x| ≤ 1/c.Q^(T+1)
  unique : ∀ z ∈ e.band 2, ∀ q : ℚ, c.Q ≤ (q.den:ℝ) → (q.den:ℝ) < e.Q →
    Strong z q → (q:ℝ) = c.x ∧ (q.den:ℝ) = c.Q

variable (t : Window) (p : Node)

theorem width : p.Q^t.w ≤ (p.Q^(t.w-1))^2 := by
  rw [← Real.rpow_mul_natCast p.positive.le]
  apply Real.rpow_le_rpow_of_exponent_le p.one
  push_cast
  linarith only [t.order]

theorem scale : 16777216*p.Q^t.w ≤ (t.R p)^2 := by
  have hp := p.positive
  have hs : p.Q^(t.w-1) ≤ p.Q^t.θ := Real.rpow_le_rpow_of_exponent_le p.one t.rate
  apply (mul_le_mul_of_nonneg_left ((width t p).trans
    (pow_le_pow_left₀ (by positivity) hs 2)) (by norm_num : (0:ℝ) ≤ 16777216)).trans
  rw [Window.R,mul_pow, mul_pow]
  exact mul_le_mul_of_nonneg_right (by nlinarith only [t.scale]) (by positivity)

theorem total : (t.R p)^2/(65536*p.Q^t.w) ≤ (t.N p:ℝ) := by
  have hp := p.positive
  apply le_trans _ (t.count p)
  rw [Window.R,Real.rpow_sub hp,mul_comm (2:ℝ) t.θ,Real.rpow_mul hp.le,Real.rpow_two]
  exact le_of_eq (by field_simp; ring)

theorem next_width (he : t.R p ≤ 16*e.Q)
    (hs : |e.x-p.x| ≤ 1/(128*p.Q^t.w)) (hz : z ∈ e.band 2) :
    |z-p.x| ≤ 1/(64*p.Q^t.w) := by
  have h₁ := p.positive
  have h₂ := e.positive
  have h₃ := (scale t p).trans (pow_le_pow_left₀ (t.Rpos p).le he 2)
  have h₄ : 1/(64*e.Q^2) ≤ 1/(128*p.Q^t.w) := by
    apply one_div_le_one_div_of_le (by positivity)
    linarith only [h₃,show 0 < p.Q^t.w by positivity]
  have h := (abs_sub_le z e.x p.x).trans (add_le_add ((narrow hz).trans h₄) hs)
  exact h.trans_eq (by ring)

theorem leg {n : ℕ} (hn : t.R p ≤ (2:ℝ)^n)
    (hl : 256*t.A*p.Q^t.θ ≤ e.Q) (hu : e.Q ≤ t.R p)
    (hs : |e.x-p.x| ≤ 1/(128*p.Q^t.w))
    (hg : e.x ∉ reject p.x (p.Q^t.w) (t.R p) (p.Q^(t.w-1)) n) :
    Leg p e (t.w-1) t.θ (4096*t.A) := by
  have hp := p.positive
  have h₀ : p.Q ≤ p.Q^t.θ := Real.self_le_rpow_of_one_le p.one t.large.le
  have h₁ := one_le_mul_of_one_le_of_one_le t.scale (Real.one_le_rpow p.one (zero_le_one.trans t.large.le))
  have h₂ := le_mul_of_one_le_left (show 0 ≤ p.Q^t.θ by positivity) t.scale
  have h₃ : p.Q+1 ≤ e.Q := by nlinarith only [hl,h₀,h₁,h₂]
  have h₄ : t.R p ≤ 16*e.Q := by rw [Window.R]; linarith only [hl]
  have hY := Real.one_le_rpow p.one (show 0 ≤ t.w-1 by linarith only [t.order])
  refine ⟨h₃,by nlinarith only [hl,h₁,h₂],hu,?_,?_,?_⟩
  · intro z hz
    exact p.band_iff.mpr ((next_width t p h₄ hs hz).trans
      (one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le p.one t.order.le)
          (by norm_num))))
  · intro z hz
    rw [sub_add_cancel]
    refine ⟨le_of_not_gt (fun he => hg (Or.inl
      (near_parent (by linarith only [h₃] : p.Q < e.Q) hu hz he.le))),?_⟩
    apply (next_width t p h₄ hs hz).trans
    exact one_div_le_one_div_of_le (by positivity)
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  intro z hz q hq he hh
  have hv := next_width t p h₄ hs hz
  rcases le_total (q.den:ℝ) (p.Q^(t.w-1)) with h | h
  · apply early hh hq h
    rwa [mul_comm p.Q,← Real.rpow_add_one hp.ne',sub_add_cancel]
  exact (hg (Or.inr (middle hh h he hY hu (by positivity) (width t p) hv hz hn))).elim

end Sumsets.Spectra.Cut
