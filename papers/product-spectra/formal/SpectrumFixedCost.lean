module

public import SpectrumTurn

/-! Fixed costs and their inverse. A dimension test is a concave quadratic in the selected ratio. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Duo

variable {W x y a b u v r t d g s : ℝ}

@[expose] def length (x a t : ℝ) := (t-x)/a
@[expose] def move (x a t s : ℝ) := (s+t-1)/length x a t

theorem criterion (ht : x+a < t) (hp : 1 < t) :
    d ≤ value x a t ↔ 0 ≤ (2-d*(1+t))*(t-x-a)-a*(t-1) := by
  rw [value,le_div_iff₀ (by linarith only [hp]),le_sub_comm,cost,div_le_iff₀
    (by linarith only [ht]),sub_nonneg]

theorem between (hx : x+a < u) (hu : 1 < u) (h₁ : u ≤ t) (h₂ : t ≤ v)
    (hd : 0 ≤ d) (h : d ≤ value x a u) (h' : d ≤ value x a v) :
    d ≤ value x a t := by
  rcases eq_or_lt_of_le (h₁.trans h₂) with he|he
  · rwa [le_antisymm (h₂.trans he.ge) h₁]
  rw [criterion hx hu] at h
  rw [criterion (hx.trans_le he.le) (hu.trans_le he.le)] at h'
  rw [criterion (hx.trans_le h₁) (hu.trans_le h₁)]
  apply nonneg_of_mul_nonneg_left _ (sub_pos.mpr he)
  linarith only [mul_nonneg h (sub_nonneg.mpr h₂),mul_nonneg h' (sub_nonneg.mpr h₁),
    mul_nonneg hd (mul_nonneg (sub_nonneg.mpr he.le)
      (mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)))]

namespace Allowed
variable (h : Allowed W x y a b)
local notation "t₀" => turn x y a b
include h

theorem pos_at (ht : t₀ ≤ t) : 0 < t-x-a := by linarith only [h.turn_gt,ht]
theorem apart (ht : t₀ ≤ t) : 0 < t-x := h.turn_gap.trans_le (sub_le_sub_right ht _)
theorem duration (ht : t₀ ≤ t) : t ≤ length x a t :=
  (le_div_iff₀' h.ap).mpr (h.cap_at ht)

theorem long (ht : t₀ ≤ t) : 1 < length x a t :=
  (h.turn_one.trans_le ht).trans_le (h.duration ht)
theorem len_pos (ht : t₀ ≤ t) : 0 < length x a t := zero_lt_one.trans (h.long ht)

theorem decompose (ht : t₀ ≤ t) :
    cost x a t = a+a*(x-1+a)/(t-x-a) := by
  have hp := h.pos_at ht
  unfold cost
  field_simp
  ring

theorem lower (ht : t₀ ≤ t) : a < cost x a t := by
  rw [h.decompose ht]
  exact lt_add_of_pos_right _ (div_pos (mul_pos h.ap h.coeff) (h.pos_at ht))

theorem upper (ht : t₀ ≤ t) : cost x a t ≤ 1 := by
  rw [cost,div_le_iff₀ (h.pos_at ht)]
  linarith only [h.cap_at ht]

theorem monotone (hu : t₀ ≤ u) (hv : u ≤ v) : cost x a v ≤ cost x a u := by
  rw [h.decompose hu,h.decompose (hu.trans hv)]
  exact add_le_add_right (div_le_div_of_nonneg_left (mul_pos h.ap h.coeff).le
    (h.pos_at hu) (by linarith only [hv])) _

theorem value_pos (ht : t₀ ≤ t) : 0 < value x a t :=
  div_pos (by linarith only [h.upper ht]) (by linarith only [ht,h.turn_one])

theorem fixed (ht : t₀ ≤ t) : move x a t (cost x a t) = cost x a t := by
  rw [move,div_eq_iff (h.len_pos ht).ne',length,cost]
  have h₁ := h.ap
  have h₂ := h.pos_at ht
  field_simp
  ring

theorem position (hg : a < g) (ht : t₀ ≤ t) :
    (inverse x a g ≤ t ↔ cost x a t ≤ g) ∧ (t ≤ inverse x a g ↔ g ≤ cost x a t) := by
  rw [h.decompose ht,inverse,← le_sub_iff_add_le',div_le_iff₀ (sub_pos.mpr hg),
    ← le_sub_iff_add_le',div_le_iff₀ (h.pos_at ht),
    ← sub_le_iff_le_add',le_div_iff₀ (sub_pos.mpr hg),
    ← sub_le_iff_le_add',le_div_iff₀ (h.pos_at ht)]
  constructor <;> constructor <;> intro <;> linarith

theorem inversion (hg : a < g) (ht : g ≤ cost x a t₀) :
    cost x a (inverse x a g) = g := by
  have hs := (h.position hg le_rfl).2.mpr ht
  exact le_antisymm ((h.position hg hs).1.mp le_rfl) ((h.position hg hs).2.mp le_rfl)

end Allowed
end Sumsets.Spectra.Duo
