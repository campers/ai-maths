module

public import SpectrumBinaryFactor

/-! An element of the rational field with 2-adic norm one is congruent to one. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Binary
open Polynomial IntermediateField

variable {x y z a b c t u v : A} {n m k : ℕ}

theorem int_le (i : ℤ) : ‖(i:A)‖ ≤ 1 :=
  ultra.apply_intCast_le_one (by simp) norm_one norm_neg

theorem unit_close {i : ℤ} (hi : ‖(i:A)‖ = 1) : Close (i:A) 1 := by
  have he : ‖2*((i/2:ℤ):A)‖ < 1 := by
    rw [norm_mul,two]
    linarith only [int_le (i/2)]
  rcases (by omega : i = 2*(i/2) ∨ i = 2*(i/2)+1) with hs|hs
  · have h : (i:A) = 2*((i/2:ℤ):A) := by exact_mod_cast hs
    exact False.elim (he.ne (h ▸ hi))
  have h : (i:A) = 2*((i/2:ℤ):A)+1 := by exact_mod_cast hs
  rw [Close,h,add_sub_cancel_right,norm_one]
  exact he

theorem rational_unit (q : ℚ) (h : ‖(q:A)‖ = 1) : Close (q:A) 1 := by
  have hd : (q.den:A) ≠ 0 := by exact_mod_cast q.den_nz
  have hn : ‖(q.num:A)‖ = ‖(q.den:A)‖ := by
    rw [Rat.cast_def,norm_div,div_eq_iff (norm_ne_zero_iff.mpr hd),one_mul] at h
    exact h
  have hu : ‖(q.den:A)‖ = 1 := by
    refine (nat_le _).eq_of_not_lt ?_
    intro he
    obtain ⟨i,j,hij⟩ := q.isCoprime_num_den
    have hv : (i:A)*q.num+(j:A)*q.den = 1 := by exact_mod_cast hij
    have hl : ‖(i:A)*q.num+(j:A)*q.den‖ < 1 := by
      rw [← hn] at he
      refine add_lt ?_ ?_
      · rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (int_le i)).trans_lt he
      rw [norm_mul,← hn]
      exact (mul_le_of_le_one_left (norm_nonneg _) (int_le j)).trans_lt he
    rw [hv,norm_one] at hl
    exact lt_irrefl _ hl
  have hv : Close (q.den:A) 1 := by
    simpa using unit_close (i:=(q.den:ℤ)) (by simpa using hu)
  have hr := (unit_close (hn.trans hu)).cancel hv
  rw [Close,Rat.cast_def,div_sub_one hd,norm_div,hu,div_one]
  exact hr

theorem neg_close (ha : Close a 1) : Close (-a) 1 := by
  rw [Close,norm_one,show -a-1=-(a-1)-2 by ring]
  rw [Close,norm_one] at ha
  exact sub_lt (by rwa [norm_neg]) (by rw [two]; norm_num)

theorem two_close (ha : Close a 1) (hb : Close b 1) : ‖a+b‖ < 1 := by
  simpa using ha.cancel (neg_close hb)

end Sumsets.Spectra.IntegerFamily.Binary
