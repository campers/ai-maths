module

public import SpectrumBinaryReduction

/-! Leading terms of the columns on the circle and at zero, including the constant shift. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Binary
open Polynomial IntermediateField

variable {x y z a b c t u v : A} {n m k : ℕ} {p q r d : ℚ}

theorem shift_lt (m : ℕ) (hm : 0 < m) (hc : ‖4*(d:A)‖ ≤ 1) :
    ‖(shift d (2*m):A)‖ < (1/2:ℝ)^m := by
  have he : ‖(11:A)‖ = 1 := by have hu := unit 5; norm_num at hu; exact hu
  have hb : ‖(7452:A)/11‖ ≤ 1 := by
    rw [norm_div,he,div_one]
    simpa using nat_le 7452
  have ht : (shift d (2*m):A) = 2^(8*m)*(7452/11)*(4*(d:A)) := by
    unfold shift
    push_cast
    rw [show (16:A)=2^4 by norm_num,← pow_mul,show 4*(2*m)=8*m by omega]
    ring
  rw [ht,norm_mul,norm_mul,norm_pow,two]
  refine (mul_le_of_le_one_right (by positivity) hc).trans_lt ?_
  refine (mul_le_of_le_one_right (by positivity) hb).trans_lt ?_
  rw [show 8*m=m+7*m by omega,pow_add]
  exact mul_lt_of_lt_one_right (by positivity)
    (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))

theorem shift_bound (h : branches p q r d (2*m)) (hm : 0 < m) (hc : ‖4*(d:A)‖ ≤ 1) :
    ‖(r:A)‖ < (1/2:ℝ)^m := by
  rcases h with ⟨_,_,rfl⟩|⟨_,_,rfl⟩
  · rw [Rat.cast_zero,norm_zero]; positivity
  exact shift_lt m hm hc

theorem Initial.origin (hi : Initial p q) (hr : ‖(r:A)‖ < (1/2:ℝ)^m) :
    ‖L p q 0 (2*m)+r‖ = (1/2:ℝ)^m ∧ ‖R p q 0 (2*m)‖ < (1/2:ℝ)^m := by
  rw [(columns' p q 0).1.at_zero,(columns' p q 0).2.at_zero,
      (first' p q 0).1,(first' p q 0).2]
  have ht : ‖(-14:A)^m*p‖ = (1/2:ℝ)^m := by
    rw [norm_mul,hi.odd.eq,norm_one,mul_one,norm_pow,norm_neg,fourteen]
  rw [ultra.add_eq_left_of_lt norm_neg (hr.trans_eq ht.symm),ht,norm_mul,norm_pow,norm_neg,fourteen]
  exact ⟨rfl,mul_lt_of_lt_one_right (by positivity) hi.even⟩

theorem Radius.row (hz : Radius z (2^k)) (hi : Initial p q) :
    Close (R p q z (2*2^k)) (z^(2*2^k-1)) := by
  have hb : ‖R p q z 0‖ < 1 := by rw [(first' p q z).2]; exact hi.even
  have hg := hz.product (columns' p q z).2 hb.le (hi.start hz.lt).2
  have hv := (columns' p q z).2.step k
  rw [pow_succ'] at hv
  rw [hv]
  apply hg.remove
  rw [norm_mul,norm_pow,norm_pow,hz.eq,(det_close hz.lt).eq,fourteen]
  exact mul_lt_of_lt_one_right (by positivity) hb

theorem Radius.column (hz : Radius z (2^k)) (hi : Initial p q)
    (hr : ‖(r:A)‖ < (1/2:ℝ)^(2^k)) :
    ‖L p q z (2*2^k)+r-(z^(2*2^k-1)-14^(2^k))‖ < (1/2:ℝ)^(2^k) := by
  have ha : Close (L p q z 0) 1 := by rw [(first' p q z).1]; exact hi.odd
  have hg := hz.product (columns' p q z).1 (by rw [ha.eq,norm_one]) (hi.start hz.lt).1
  have hv := (columns' p q z).1.step k
  rw [pow_succ'] at hv
  have ht := ((det_close hz.lt).pow (2^k)).one ha
  rw [Close,norm_pow,hz.eq] at hg
  rw [Close,norm_pow,fourteen] at ht
  rw [hv,show ∀ a b c d e : A, a-b+c-(d-e) = (a-d)-(b-e)+c by intros;ring]
  exact add_lt (sub_lt hg ht) hr

end Sumsets.Spectra.IntegerFamily.Binary
