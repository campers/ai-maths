module

public import Lattice

/-! The two exponents of a window govern approximation and denominator growth.
The branching exponent b is chosen so that b (θ - 1) = 2 θ - w. -/

public section
noncomputable section
open Filter Set
namespace Sumsets
open Node

structure Window where
  w : ℝ
  θ : ℝ
  b : ℝ
  A : ℝ
  order : 2 < w
  rate : w - 1 ≤ θ
  bal : b * (θ - 1) = 2*θ - w
  scale : 1 ≤ A
  slack : (4096 * A)^b ≤ A^2

namespace Window
variable (t : Window) (c : Node)

theorem large : 1 < t.θ := by linarith only [t.rate,t.order]
theorem base : 0 < t.A := zero_lt_one.trans_le t.scale
theorem low : 1 ≤ t.b := by
  apply le_of_mul_le_mul_right _ (sub_pos.mpr t.large)
  linarith only [t.bal, t.rate]
theorem high : t.b < 2 := by
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr t.large).le
  linarith only [t.bal,t.order]
theorem bpos : 0 < t.b := zero_lt_one.trans_le t.low
theorem wpos : 0 < t.w := by linarith [t.order]

theorem existence {w θ : ℝ} (hw : 2 < w) (hθ : w-1 ≤ θ) :
    ∃ t : Window, t.w = w ∧ t.θ = θ ∧ t.b = (2*θ-w)/(θ-1) := by
  let b := (2*θ-w)/(θ-1)
  have hp : 0 < θ-1 := by linarith
  have hb : b < 2 := (div_lt_iff₀ hp).mpr (by linarith)
  obtain ⟨A,hA,hh⟩ := ((eventually_ge_atTop 1).and
    ((tendsto_rpow_atTop (sub_pos.mpr hb)).eventually (eventually_ge_atTop (4096^b)))).exists
  have ha : 0 < A := zero_lt_one.trans_le hA
  rw [Real.rpow_sub ha, Real.rpow_two, le_div_iff₀ (by positivity),
    ← Real.mul_rpow (by norm_num) ha.le] at hh
  exact ⟨⟨w,θ,b,A,hw,hθ,div_mul_cancel₀ _ hp.ne',hA,hh⟩,rfl,rfl,rfl⟩

def m : ℕ := ⌈256 * t.A * c.Q ^ (t.θ - 1)⌉₊
def n : ℕ := ⌈t.A * c.Q ^ (t.θ - t.w + 1)⌉₊
abbrev Choice := Pair (t.m c) (t.n c)
@[expose] def R : ℝ := 4096 * t.A * c.Q^t.θ

theorem Rpos : 0 < t.R c := by
  have := t.base
  have := c.positive
  unfold R
  positivity

theorem mlow : 256 * t.A * c.Q ^ (t.θ-1) ≤ t.m c := Nat.le_ceil _
theorem nlow : t.A * c.Q ^ (t.θ-t.w+1) ≤ t.n c := Nat.le_ceil _

theorem mhigh : (t.m c : ℝ) ≤ 257 * t.A * c.Q ^ (t.θ-1) := by
  have := t.base
  have := c.positive
  have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ 256 * t.A * c.Q ^ (t.θ-1))
  unfold m
  linarith only [h,one_le_mul_of_one_le_of_one_le t.scale
    (Real.one_le_rpow c.one (sub_nonneg.mpr t.large.le))]

theorem nhigh : (t.n c : ℝ) ≤ 2 * t.A * c.Q ^ (t.θ-t.w+1) := by
  have := t.base
  have := c.positive
  have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ t.A * c.Q ^ (t.θ-t.w+1))
  unfold n
  linarith only [h,one_le_mul_of_one_le_of_one_le t.scale
    (Real.one_le_rpow c.one (show 0 ≤ t.θ-t.w+1 by linarith [t.rate]))]

theorem grow (i : t.Choice c) : 256 * t.A * c.Q^t.θ ≤ (c.jump i).Q := by
  have hi : (t.m c : ℝ) ≤ i.val.1 := Nat.cast_le.mpr (bounds i).1.1.le
  have hp := c.positive
  have h := mul_le_mul_of_nonneg_right ((t.mlow c).trans hi) hp.le
  rw [mul_assoc, ← Real.rpow_add_one hp.ne', sub_add_cancel] at h
  rw [jump_den]
  exact h.trans (le_add_of_nonneg_right (by positivity))

theorem cap (i : t.Choice c) : (c.jump i).Q ≤ t.R c := by
  have hi : (i.val.1 : ℝ) ≤ 8 * t.m c := by exact_mod_cast (bounds i).1.2
  have hj : (i.val.2 : ℝ) ≤ t.n c := Nat.cast_le.mpr (bounds i).2.1.2
  have hp := c.positive
  have := t.base
  have h₁ := Real.rpow_le_rpow_of_exponent_le c.one
    (show t.θ-t.w+1 ≤ t.θ-1 by linarith only [t.order])
  have h₂ := (t.nhigh c).trans (mul_le_mul_of_nonneg_left h₁ (by positivity))
  have h : (i.val.1 : ℝ) + i.val.2 ≤ 4096 * t.A * c.Q ^ (t.θ-1) := by
    linarith only [hi,hj,t.mhigh c,h₂,show 0 ≤ t.A * c.Q ^ (t.θ-1) by positivity]
  rw [jump_den]
  calc
    _ ≤ ((i.val.1 : ℝ) + i.val.2) * c.Q := by rw [add_mul]; gcongr; exact Nat.cast_le.mpr c.le
    _ ≤ 4096 * t.A * c.Q ^ (t.θ-1) * c.Q := mul_le_mul_of_nonneg_right h hp.le
    _ = _ := by rw [mul_assoc, ← Real.rpow_add_one hp.ne', sub_add_cancel]; rfl

theorem twice (i : t.Choice c) : 2*c.Q ≤ (c.jump i).Q := by
  have h := Real.rpow_le_rpow_of_exponent_le c.one t.large.le
  rw [Real.rpow_one] at h
  apply le_trans _ (t.grow c i)
  exact mul_le_mul (by linarith [t.scale]) h c.positive.le (by linarith [t.base])

theorem step (i : t.Choice c) :
    |(c.jump i).x - c.x| ≤ 1 / (128 * c.Q ^ t.w) := by
  have hp := c.positive
  have hi := (c.jump i).positive
  rw [jump_step, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have hj := (Nat.cast_le (α := ℝ) |>.mpr (bounds i).2.1.2).trans (t.nhigh c)
  refine (mul_le_mul_of_nonneg_right hj (by positivity)).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left (t.grow c i) hp.le)
  rw [mul_mul_mul_comm, ← Real.rpow_add hp, show t.θ-t.w+1+t.w = t.θ+1 by ring,
    Real.rpow_add_one hp.ne']
  exact le_of_eq (by ring)

theorem nested (i : t.Choice c) : (c.jump i).band t.w ⊆ c.band t.w := by
  have hp := c.positive
  have h₁ : 2 * c.Q ^ t.w ≤ (c.jump i).Q ^ t.w := by
    apply le_trans _ (Real.rpow_le_rpow (by positivity) (t.twice c i) t.wpos.le)
    rw [Real.mul_rpow (by norm_num) hp.le]
    exact mul_le_mul_of_nonneg_right
      (Real.self_le_rpow_of_one_le (by norm_num) (by linarith [t.order])) (by positivity)
  intro z hz
  apply c.band_iff.mpr
  apply (abs_sub_le z (c.jump i).x c.x).trans
  refine (add_le_add ((c.jump i).band_iff.mp hz) (t.step c i)).trans ?_
  calc
    _ ≤ 1 / (64 * (2 * c.Q ^ t.w)) + 1 / (128 * c.Q ^ t.w) := by gcongr
    _ = _ := by field_simp; norm_num

end Window
end Sumsets
