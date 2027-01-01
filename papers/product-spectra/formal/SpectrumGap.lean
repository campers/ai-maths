module

public import SpectrumSelect
public import ProductDistance

/-! Compare the number of intervening children with the distance between two final points. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Cut
open Sumsets.Back Sumsets.Node Sumsets.MulGrid

variable {a X Y R B η z u v : ℝ} {q : ℚ} {c e : Node}

namespace Family
variable {T L D d w : ℝ} (s : Family c T L D)

theorem positive (hD : 1 ≤ D) : 0 < D*c.Q^L :=
  mul_pos (zero_lt_one.trans_le hD) (Real.rpow_pos_of_pos c.positive L)

theorem nonempty (hD : 1 ≤ D) : 0 < s.N := by
  have := c.positive
  have h : 0 < (s.N:ℝ) := lt_of_lt_of_le (by have := positive (c:=c) (L:=L) hD; positivity) s.count
  exact_mod_cast h

private theorem radius (i j : Fin s.N) :
    1/(64*(s.nodes i).Q^2) ≤ 1/(4*((s.nodes i).Q*(s.nodes j).Q)) := by
  have hp := (s.nodes i).positive
  have hp' := (s.nodes j).positive
  apply one_div_le_one_div_of_le (by positivity)
  have hc := (s.step j).hi.trans (s.wide i)
  nlinarith only [mul_le_mul_of_nonneg_left hc hp.le]

theorem separate {i j : Fin s.N} (hne : i ≠ j) {x y : ℝ}
    (hx : x ∈ (s.nodes i).band 2) (hy : y ∈ (s.nodes j).band 2) :
    |(j.val:ℝ)-i.val| ≤ 2*(D*c.Q^L)^2*|x-y| := by
  have hp := (s.nodes i).positive
  have hp' := (s.nodes j).positive
  have hr := hp.trans_le (s.step i).hi
  have hstep (k m : Fin s.N) (hkm : k < m) :
      1 ≤ (D*c.Q^L)^2*((s.nodes m).x-(s.nodes k).x) := by
    have e : (s.nodes k).x < (s.nodes m).x := s.sorted hkm
    have hg := rational_gap e.ne'
    rw [abs_of_pos (sub_pos.mpr e)] at hg
    rw [← div_le_iff₀' (by positivity)]
    apply le_trans _ hg
    rw [sq]
    exact one_div_le_one_div_of_le (mul_pos (s.nodes m).positive (s.nodes k).positive)
      (mul_le_mul (s.step m).hi (s.step k).hi (s.nodes k).positive.le hr.le)
  have h₁ := (narrow hx).trans (s.radius i j)
  have h₂ := (narrow hy).trans (s.radius j i)
  rw [mul_comm (s.nodes j).Q] at h₂
  have ht := abs_sub_le (s.nodes i).x x (s.nodes j).x
  rw [abs_sub_comm (s.nodes i).x x] at ht
  have hi := rational_gap (s.sorted.injective.ne hne)
  have he : 4 * (1 / (4 * ((s.nodes i).Q * (s.nodes j).Q))) =
      1 / ((s.nodes i).Q * (s.nodes j).Q) := by field_simp
  have hb : |(s.nodes i).x-(s.nodes j).x| ≤ 2*|x-y| := by
    linarith only [h₁,h₂,ht,abs_sub_le x y (s.nodes j).x,hi,he]
  rw [mul_assoc (2 : ℝ), mul_left_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left hb (sq_nonneg _))
  rcases lt_or_gt_of_ne hne with h|h
  · rw [abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr h)),abs_sub_comm,
      abs_of_pos (sub_pos.mpr (s.sorted h))]
    exact ordered_steps hstep i j h.le
  rw [abs_sub_comm (j.val:ℝ),abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr h)),
      abs_of_pos (sub_pos.mpr (s.sorted h))]
  exact ordered_steps hstep j i h.le

theorem divided (hp : 0 < s.N) (hd : 0 ≤ d) (hd' : d ≤ 1) (hw : (T+1)*d ≤ w)
    (a b : Param) (he : chooseDigit hp a ≠ chooseDigit hp b) {x y : ℝ}
    (hx : x ∈ (s.nodes (chooseDigit hp a)).band 2)
    (hy : y ∈ (s.nodes (chooseDigit hp b)).band 2) :
    1/(2*(D*c.Q^L)^2) ≤ |x-y| ∧ 1/c.Q^w*|a.val-b.val| ≤ 8388608*|x-y|^d := by
  have h₁ := s.separate he hx hy
  have hR := (s.nodes (chooseDigit hp a)).positive.trans_le (s.step _).hi
  have hQ := c.positive
  refine ⟨(div_le_iff₀' (by positivity)).mpr ((apart he).trans h₁),?_⟩
  have h₂ := (MulGrid.split hp a b he).trans (mul_le_mul_of_nonneg_left h₁ (by norm_num))
  have h₃ : 1/c.Q^(T+1)*|a.val-b.val| ≤ 8388608*|x-y| := by
    have h₀ : (D*c.Q^L)^2*(1/c.Q^(T+1)) ≤ 131072*(s.N:ℝ) := by
      apply le_trans _ (mul_le_mul_of_nonneg_left s.count (by norm_num : (0:ℝ) ≤ 131072))
      exact le_of_eq (by ring)
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hR)
    linarith only [h₂,mul_le_mul_of_nonneg_right h₀ (abs_nonneg (a.val-b.val)),
      mul_nonneg (sq_nonneg (D*c.Q^L)) (abs_nonneg (x-y))]
  have h₄ := Real.rpow_le_rpow (by positivity) h₃ hd
  rw [Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow (by norm_num)
    (by positivity), Real.div_rpow (by norm_num) (by positivity), Real.one_rpow,
    ← Real.rpow_mul hQ.le] at h₄
  apply le_trans _ (h₄.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_self_of_one_le (by norm_num) hd') (by positivity)))
  exact mul_le_mul (one_div_le_one_div_of_le (by positivity)
    (Real.rpow_le_rpow_of_exponent_le c.one hw))
    (Real.self_le_rpow_of_le_one (abs_nonneg _) (unit_bound a b) hd')
    (by positivity) (by positivity)

end Family
end Sumsets.Spectra.Cut
