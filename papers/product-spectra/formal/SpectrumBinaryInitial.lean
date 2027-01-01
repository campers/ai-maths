module

public import SpectrumBinaryTwoColumns

/-! The initial conditions needed at two are shared by both columns of (23) and (24). -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Binary
open Polynomial IntermediateField

variable {x y z a b c t u v : A} {n m k : ℕ} {p q r d : ℚ}

theorem Close.plus (h : Close a b) (hs : ‖x‖ < ‖b‖) : Close (a+x) b := by
  simpa using h.remove (z:=-x) (by rwa [norm_neg])

theorem odd_fifteen (h : ‖z‖ < 1) : Close (15-z) 1 := by
  have ht := odd_close 7
  norm_num at ht
  exact ht.remove (by rwa [norm_one])

theorem times_tiny (ha : ‖a‖ ≤ 1) (hb : ‖b‖ < 1) : ‖a*b‖ < 1 :=
  (norm_mul _ _).trans_lt ((mul_le_of_le_one_left (norm_nonneg _) ha).trans_lt hb)

structure Initial (p q : ℚ) : Prop where
  odd : Close (p:A) 1
  even : ‖(q:A)‖ < 1

theorem initial (h : branches p q r d n) : Initial p q := by
  rcases h with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩
  · exact ⟨by simpa [left,G,column] using col_zero.1,
      by simpa [right,J,column] using col_zero.2.trans_lt (show (1:ℝ)/2 < 1 by norm_num)⟩
  constructor
  · simp [Close]
  have hu := half 4
  norm_num at hu ⊢
  exact hu.trans_lt (by norm_num)

@[expose] def L (p q : ℚ) (z : A) (n : ℕ) := aeval z (G p q n)
@[expose] def R (p q : ℚ) (z : A) (n : ℕ) := aeval z (J p q n)

theorem first' (p q : ℚ) (z : A) : L p q z 0 = p ∧ R p q z 0 = q := by
  simp [L,R,J,G,column]

theorem advance' (p q : ℚ) (z : A) (n : ℕ) :
    L p q z (n+1) = R p q z n-L p q z n ∧
      R p q z (n+1) = (z-15)*L p q z n+(z+1)*R p q z n := by
  simp [L,R,G_next,J_next]

theorem columns' (p q : ℚ) (z : A) : Rec z (L p q z) ∧ Rec z (R p q z) := by
  constructor
  · intro i
    rw [(advance' p q z (i+1)).1,(advance' p q z i).1,(advance' p q z i).2]
    ring
  intro i
  rw [(advance' p q z (i+1)).2,(advance' p q z i).1,(advance' p q z i).2]
  ring

theorem Initial.start (hi : Initial p q) (h : ‖z‖ < 1) :
    Close (L p q z 1) 1 ∧ Close (R p q z 1) 1 := by
  obtain ⟨hl,hr⟩ := advance' p q z 0
  rw [hl,hr,(first' p q z).1,(first' p q z).2]
  constructor
  · rw [sub_eq_neg_add]
    exact (neg_close hi.odd).plus (by rw [norm_one];exact hi.even)
  have ht : Close (z-15) 1 := by simpa using neg_close (odd_fifteen h)
  apply (ht.one hi.odd).plus
  rw [norm_one]
  exact times_tiny ((ultra _ _).trans (max_le h.le norm_one.le)) hi.even

end Sumsets.Spectra.IntegerFamily.Binary
