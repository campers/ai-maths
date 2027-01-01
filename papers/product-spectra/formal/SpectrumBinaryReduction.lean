module

public import SpectrumBinaryInitial

/-! A single quadratic test works for every c with 4c integral at two. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Binary
open Polynomial IntermediateField

variable {x y z a b c t u v : A} {n m k : ℕ} {p q r d : ℚ}

/-- Congruence inside the closed unit ball. -/
structure Reduce (x y : A) : Prop where
  bound : ‖y‖ ≤ 1
  err : ‖x-y‖ < 1

theorem Reduce.norm_le (h : Reduce x y) : ‖x‖ ≤ 1 :=
  (sub_add_cancel x y) ▸ (ultra (x-y) y).trans (max_le h.err.le h.bound)

theorem Reduce.same (hx : ‖x‖ ≤ 1) : Reduce x x := ⟨hx,by simp⟩

theorem Reduce.zero (hx : ‖x‖ < 1) : Reduce x 0 := ⟨by simp,by simpa using hx⟩

theorem Reduce.one (hx : Close x 1) : Reduce x 1 := ⟨norm_one.le,by simpa [Close] using hx⟩

theorem Reduce.sub (h : Reduce x y) (g : Reduce a b) : Reduce (x-a) (y-b) := by
  refine ⟨sub_le h.bound g.bound,?_⟩
  rw [show x-a-(y-b) = (x-y)-(a-b) by ring]
  exact sub_lt h.err g.err

theorem Reduce.add (h : Reduce x y) (g : Reduce a b) : Reduce (x+a) (y+b) := by
  refine ⟨(ultra _ _).trans (max_le h.bound g.bound),?_⟩
  rw [show x+a-(y+b) = (x-y)+(a-b) by ring]
  exact add_lt h.err g.err

theorem Reduce.mul (h : Reduce x y) (g : Reduce a b) : Reduce (x*a) (y*b) := by
  refine ⟨by rw [norm_mul];exact (mul_le_of_le_one_left (norm_nonneg _) h.bound).trans g.bound,?_⟩
  rw [show x*a-y*b = a*(x-y)+y*(a-b) by ring]
  exact add_lt (times_tiny g.norm_le h.err) (times_tiny h.bound g.err)

theorem Reduce.sq (h : Reduce x y) : Reduce (x^2) (y^2) := by
  simpa only [pow_two] using h.mul h

theorem reduce_div {s : ℝ} (ht : ‖t‖ = s) (hp : 0 < s)
    (hy : ‖y‖ ≤ 1) (he : ‖x-y*t‖ < s) : Reduce (x/t) y := by
  have hn := norm_pos_iff.mp (hp.trans_eq ht.symm)
  refine ⟨hy,?_⟩
  rwa [div_sub' hn,mul_comm t y,norm_div,ht,div_lt_one hp]

theorem reduce_test (hc : ‖c‖ ≤ 1) :
    ∃ y : A, ‖y‖ = 1 ∧ y^2+(c-2)*y+1 = 0 := by
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq ((c-2)^2-4) (show 0 < 2 by decide)
  let y := (u-(c-2))/2
  have he : y^2+(c-2)*y+1 = 0 := by
    dsimp only [y]
    linear_combination hu / 4
  have hb := sub_le hc (show ‖(2:A)‖ ≤ 1 by rw [two];norm_num)
  refine ⟨y,?_,he⟩
  have hs : ‖(c-2)*y‖ ≤ ‖y‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hb
  rcases lt_trichotomy ‖y‖ 1 with hy|hy|hy
  · have hf : ‖y^2+(c-2)*y‖ < 1 :=
      add_lt (by rw [pow_two];exact times_tiny hy.le hy) (hs.trans_lt hy)
    rw [eq_neg_of_add_eq_zero_left he,norm_neg,norm_one] at hf
    exact False.elim (lt_irrefl _ hf)
  · exact hy
  have ht : ‖y‖ < ‖y^2‖ := by
    rw [norm_pow,pow_two]
    exact lt_mul_of_one_lt_right (zero_lt_one.trans hy) hy
  have hf := add_lt (hs.trans_lt ht) (show ‖(1:A)‖ < ‖y^2‖ by rw [norm_one];exact hy.trans ht)
  rw [add_assoc] at he
  rw [eq_neg_of_add_eq_zero_right he,norm_neg] at hf
  exact False.elim (lt_irrefl _ hf)

end Sumsets.Spectra.IntegerFamily.Binary
