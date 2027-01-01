module

public import SpectrumDrift

/-! Two incompatible cost constraints above 23/99. The comparison is quantitative throughout. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Example

variable {s t u : ℝ} {n : ℕ}

variable {s' L c : ℝ}

theorem estimate (hu : 0 < u) (hs : s ∈ Icc (0:ℝ) 1)
    (hl : 1 < L) (he : s'*L = s+t-1) (ha : 2+(3/7-u/100)*L ≤ t)
    (hc : (c-u/50)*L ≤ 1) :
    3/7+c*(s+1)-u/20 ≤ s' := by
  have h := mul_le_mul_of_nonneg_right hc (by linarith only [hs.1] : 0 ≤ s+1)
  have hh : 3/7-u/100+(c-u/50)*(s+1) ≤ s' := by
    apply le_of_mul_le_mul_right _ (zero_lt_one.trans hl)
    linarith only [he,ha,h]
  linarith only [hh,mul_le_mul_of_nonneg_left hs.2 hu.le]

theorem near_floor (hu : 0 < u) (hs : s ∈ Icc (0:ℝ) 1)
    (hl : 1 < L) (he : s'*L = s+t-1) (ha : 2+(3/7-u/100)*L ≤ t)
    (ht : t ≤ 4+u/100) :
    min (9/11-u/2) (s+u/4) ≤ s' := by
  have hc : (3/14-u/50)*L ≤ 1 := by
    linarith only [ha,ht,hu,mul_le_mul_of_nonneg_left hl.le hu.le]
  have hh := estimate hu hs hl he ha hc
  rcases le_total s (9/11-u/2) with h|h
  · exact (min_le_right _ _).trans (by linarith only [hh,h,hu])
  exact (min_le_left _ _).trans (by linarith only [hh,h,hu])

theorem visit (hu : 0 < u) (hs : s ∈ Icc (0:ℝ) 1)
    (hl : 1 < L) (he : s'*L = s+t-1) (ha : 2+(3/7-u/100)*L ≤ t)
    (hf : 9/11-u/2 ≤ s) (hv : t-3 ≤ (1/6+u/100)*L) :
    19/21-u ≤ s' := by
  have hc : (11/42-u/50)*L ≤ 1 := by linarith only [ha,hv]
  linarith only [estimate hu hs hl he ha hc,hf,hu]

theorem repel (hu : 0 < u) (hu' : u ≤ 1) (hs : s ≤ 1) (hs' : 0 ≤ s')
    (ht : 1 < t) (hl : t ≤ L) (he : s'*L = s+t-1)
    (ha : 2+(3/7-u/100)*L ≤ t)
    (hd : 23/99+u ≤ (2-s)/(1+t)) (hv : 19/21-u ≤ s) : s+u ≤ s' := by
  have hp : 3/7-u/100 ≥ 1/3 := by linarith only [hu']
  have h₁ : 3 ≤ t := by linarith only [ha,hl,
    mul_le_mul_of_nonneg_right hp (zero_lt_one.trans (ht.trans_le hl)).le]
  rw [le_div_iff₀ (by linarith only [ht])] at hd
  have h₂ : t ≤ 26/7 := by linarith only [hd,hv,mul_pos hu (zero_lt_one.trans ht)]
  have h₃ : s ≤ 2-23/99*(1+t)-4*u := by
    linarith only [hd,mul_le_mul_of_nonneg_left h₁ hu.le]
  have hg : 0 ≤ 3/7*(t-1)-(2-23/99*(1+t))*(t-17/7) := by
    linarith only [mul_nonneg (sub_nonneg.mpr h₂)
      (show 0 ≤ 103/23-t by linarith only [h₂])]
  have h₄ : (3/7-u/100)*(s+t-1) ≤ s'*(t-2) := by
    rw [← he]
    linarith only [mul_le_mul_of_nonneg_left ha hs']
  have h₅ : s+t-1 ≤ 4 := by linarith only [hs,h₂]
  apply le_of_mul_le_mul_right _ (show 0 < t-2 by linarith only [h₁])
  linarith only [hg,h₄,mul_le_mul_of_nonneg_left h₅ hu.le,
    mul_le_mul_of_nonneg_right h₃ (show 0 ≤ t-17/7 by linarith only [h₁]),
    mul_le_mul_of_nonneg_left h₁ hu.le,hu]

end Sumsets.Spectra.Example
