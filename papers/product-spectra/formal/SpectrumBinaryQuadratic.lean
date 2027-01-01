module

public import SpectrumBinaryUnits

/-! Quadratic reduction over the field with two elements and its norm consequence. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Binary
open Polynomial IntermediateField

variable {x y z a b c t u v : A} {n m k : ℕ}

/-- A root whose residue does not belong to the prime field. -/
structure Outside (y : A) : Prop where
  norm_one : ‖y‖ = 1
  different : ¬ Close y 1

theorem quadratic_unit (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (he : a*y^2+b*y+c = 0) : ‖y‖ = 1 := by
  rcases lt_trichotomy ‖y‖ 1 with h|h|h
  · have hl : ‖a*y^2+b*y‖ < 1 := by
      apply add_lt
      · rw [norm_mul,ha,one_mul,norm_pow,pow_two]
        exact (mul_le_of_le_one_right (norm_nonneg _) h.le).trans_lt h
      rwa [norm_mul,hb,one_mul]
    rw [eq_neg_of_add_eq_zero_left he,norm_neg,hc] at hl
    exact False.elim (lt_irrefl _ hl)
  · exact h
  have hu : ‖y‖ < ‖y‖^2 := by
    rw [pow_two]
    exact lt_mul_of_one_lt_right (zero_lt_one.trans h) h
  have hl : ‖b*y+c‖ < ‖y‖^2 := add_lt (by rwa [norm_mul,hb,one_mul]) (hc.trans_lt (h.trans hu))
  rw [add_assoc] at he
  rw [eq_neg_of_add_eq_zero_right he,norm_neg,norm_mul,ha,one_mul,norm_pow] at hl
  exact False.elim (lt_irrefl _ hl)

theorem outside (ha : Close a 1) (hb : Close b 1) (hc : Close c 1)
    (he : a*y^2+b*y+c = 0) : Outside y := by
  have h := hc.eq.trans norm_one
  refine ⟨quadratic_unit (ha.eq.trans norm_one) (hb.eq.trans norm_one) h he,?_⟩
  intro hy
  have hl := two_close (a:=a*y^2) (b:=b*y) (by simpa using ha.mul (hy.pow 2))
    (by simpa using hb.mul hy)
  rw [eq_neg_of_add_eq_zero_left he,norm_neg,h] at hl
  exact lt_irrefl _ hl

theorem Outside.norm_pair (h : Outside y) (r s : ℚ) :
    ‖(r:A)+(s:A)*y‖ = max ‖(r:A)‖ ‖(s:A)‖ := by
  have hs : ‖(s:A)*y‖ = ‖(s:A)‖ := by rw [norm_mul,h.norm_one,mul_one]
  rcases lt_trichotomy ‖(r:A)‖ ‖(s:A)‖ with h₁|h₁|h₁
  · rw [ultra.add_eq_right_of_lt norm_neg (h₁.trans_eq hs.symm),hs,max_eq_right h₁.le]
  · rw [max_eq_right h₁.le]
    refine ((ultra _ _).trans (max_le h₁.le hs.le)).eq_of_not_lt ?_
    intro hf
    have hp : 0 < ‖(s:A)‖ := (norm_nonneg _).trans_lt hf
    have hn := norm_pos_iff.mp hp
    have he : ‖((-(r/s):ℚ):A)‖ = 1 := by
      rw [Rat.cast_neg,Rat.cast_div,norm_neg,norm_div,h₁,div_self hp.ne']
    have ht : Close y ((-(r/s):ℚ):A) := by
      rw [Close,he,Rat.cast_neg,Rat.cast_div,sub_neg_eq_add,add_div' _ _ _ hn]
      rw [norm_div,div_lt_one hp]
      simpa [mul_comm,add_comm] using hf
    apply h.different
    rw [Close,show ‖(1:A)‖ = 1 by simp,show y-1 = (y-((-(r/s):ℚ):A))+(((-(r/s):ℚ):A)-1) by ring]
    exact add_lt (lt_of_lt_of_eq ht he)
      (lt_of_lt_of_eq (rational_unit _ he) (by simp))
  rw [ultra.add_eq_left_of_lt norm_neg (hs.trans_lt h₁),max_eq_left h₁.le]

end Sumsets.Spectra.IntegerFamily.Binary
