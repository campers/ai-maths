module

public import CoverCount

/-! The sum of the costs of the next generation is at most the cost of
the current interval. B is chosen after a small increase of the exponent. -/

public section
noncomputable section
open Set Filter
namespace Sumsets.Cover

structure Budget (w θ C d : ℝ) where
  h : ℝ
  B : ℝ
  H : ℝ
  hw : 2 < w
  hc : 1 ≤ C
  hd : 0 < d
  hh : 0 < h
  small : h < 2
  base : 1 < B
  large : 1 ≤ H
  ratio : 4 ≤ B^(w*d-h)
  cut : ∀ X ≥ H, 4*B^2*(C*B^θ)^(2-h) ≤ X^(w-h-θ*(2-h))

namespace Budget

variable {w θ C d : ℝ}

theorem exists_budget (hw : 2 < w) (hθ : w-1 ≤ θ) (hc : 1 ≤ C)
    (hd : (2*θ-w)/(θ-1)/w < d) : Nonempty (Budget w θ C d) := by
  have hw' : 0 < w := by linarith
  have ht : 0 < θ-1 := by linarith
  have hp : 0 < (2*θ-w)/(θ-1) := div_pos (by linarith) ht
  obtain ⟨h,h₀,h₁⟩ := exists_between (lt_min
    (show (2*θ-w)/(θ-1) < 2 from (div_lt_iff₀ ht).mpr (by linarith))
    (show (2*θ-w)/(θ-1) < w*d by rw [mul_comm w d]; exact (div_lt_iff₀ hw').mp hd))
  obtain ⟨hs,he⟩ := lt_min_iff.mp h₁
  have hf : 0 < w-h-θ*(2-h) := by linarith only [(div_lt_iff₀ ht).mp h₀]
  obtain ⟨B,hb,hr⟩ := ((eventually_gt_atTop 1).and
    ((tendsto_rpow_atTop (sub_pos.mpr he)).eventually (eventually_ge_atTop 4))).exists
  obtain ⟨H,hH⟩ := eventually_atTop.1 ((eventually_ge_atTop 1).and
    ((tendsto_rpow_atTop hf).eventually (eventually_ge_atTop (4*B^2*(C*B^θ)^(2-h)))))
  exact ⟨⟨h,B,H,hw,hc,(div_pos hp hw').trans hd,hp.trans h₀,hs,hb,(hH H le_rfl).1,hr,
    fun X hx => (hH X hx).2⟩⟩

variable (p : Budget w θ C d) {X Y : ℝ}

theorem Bpos : 0 < p.B := zero_lt_one.trans p.base
theorem Hpos : 0 < p.H := zero_lt_one.trans_le p.large
include p in
theorem wpos : 0 < w := by linarith [p.hw]

theorem bin_bound (hx : p.H ≤ X) (hy : X ≤ Y) (hc : Y ≤ C*(p.B*X)^θ) :
    1 + 4*(p.B*Y)^2/X^w ≤ 2 * (Y/X)^p.h := by
  have hx' := p.Hpos.trans_le hx
  have hy' := hx'.trans_le hy
  have hb := p.Bpos
  have hC := zero_lt_one.trans_le p.hc
  have hd := Real.rpow_le_rpow hy'.le hc (sub_nonneg.mpr p.small.le)
  rw [Real.mul_rpow hb.le hx'.le, ← mul_assoc C, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hx'.le] at hd
  have h₁ : 4*p.B^2*Y^(2-p.h) ≤ X^(w-p.h) := by
    apply (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 4*p.B^2)).trans
    rw [← mul_assoc]
    have h := p.cut X hx
    rw [Real.rpow_sub hx', le_div_iff₀ (by positivity)] at h
    exact h
  rw [Real.rpow_sub hy', Real.rpow_two, ← mul_div_assoc, Real.rpow_sub hx',
    div_le_div_iff₀ (by positivity) (by positivity)] at h₁
  rw [two_mul]
  refine add_le_add (Real.one_le_rpow ((one_le_div hx').mpr hy) p.hh.le) ?_
  rw [Real.div_rpow hy'.le hx'.le, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [h₁]

/-- The j-th bin uses at most 2^(-j-1) of the parent's allowance. -/
theorem saving (j : ℕ) :
    2 * (p.B^(j+1))^p.h ≤ (1/2 : ℝ)^(j+1) * (p.B^(j+1))^(w*d) := by
  have hb := p.Bpos
  have ht : (4 : ℝ)^(j+1) ≤ (p.B^(j+1))^(w*d-p.h) := by
    rw [← Real.rpow_natCast_mul hb.le, mul_comm ((j+1 : ℕ) : ℝ),
      Real.rpow_mul_natCast hb.le]
    exact pow_le_pow_left₀ (by norm_num) p.ratio _
  rw [Real.rpow_sub (by positivity),le_div_iff₀ (by positivity)] at ht
  have h₂ : (2 : ℝ) ≤ (1/2 : ℝ)^(j+1) * 4^(j+1) := by
    rw [← mul_pow,show (1/2 : ℝ)*4 = 2 by norm_num,pow_succ]
    exact le_mul_of_one_le_left (by norm_num) (one_le_pow₀ (by norm_num))
  refine (mul_le_mul_of_nonneg_right h₂ (by positivity)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ht (by positivity)

theorem cost {n : ℕ} (hx : p.H ≤ X) (j : ℕ) (he : Y = p.B^(j+1) * X)
    (hc : Y ≤ C*(p.B*X)^θ) (hn : (n : ℝ) ≤ 1+4*(p.B*Y)^2/X^w) :
    (n : ℝ) * (2/Y^w)^d ≤ (1/2 : ℝ)^(j+1) * (2/X^w)^d := by
  have hx' := p.Hpos.trans_le hx
  have hb := p.Bpos
  have hy : X ≤ Y := he ▸ le_mul_of_one_le_left hx'.le (one_le_pow₀ p.base.le)
  have h := hn.trans (p.bin_bound hx hy hc)
  rw [he,mul_div_cancel_right₀ _ hx'.ne'] at h
  have hk := h.trans (p.saving j)
  rw [he,Real.mul_rpow (by positivity) hx'.le, mul_comm ((p.B^(j+1))^w),
    ← div_div, Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
    ← mul_div_assoc,div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_right hk (by positivity)).trans_eq (by ring)

end Budget
end Sumsets.Cover
