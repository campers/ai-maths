module

public import SpectrumRootField

/-! A companion root with rational sum and product. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.AllRoots
open Polynomial

theorem expand (p : ℚ[X]) (hd : p.natDegree ≤ 2) (x : ℂ) :
    aeval x p = p.coeff 0+(p.coeff 1:ℂ)*x+(p.coeff 2:ℂ)*x^2 := by
  have he := p.as_sum_range_C_mul_X_pow' (n:=3) (by omega)
  have hh := congrArg (aeval x) he
  simpa [Finset.sum_range_succ] using hh

/-- Pair a degree-one root with itself and a quadratic root with its conjugate. -/
theorem mate {p : ℚ[X]} {z : ℂ} (hp : p ≠ 0) (hz : aeval z p = 0)
    (hd : (minpoly ℚ z).natDegree ≤ 2) :
    ∃ (w : ℂ) (b c : ℚ), aeval w p = 0 ∧ z+w = b ∧ z*w = c := by
  let q := minpoly ℚ z
  have hi : IsIntegral ℚ z := IsAlgebraic.isIntegral (K:=ℚ) ⟨_,hp,hz⟩
  have hj : 0 < q.natDegree := minpoly.natDegree_pos hi
  have hq : q.coeff q.natDegree = 1 := minpoly.monic hi
  have hr : aeval z q = 0 := minpoly.aeval ℚ z
  rw [expand q hd] at hr
  change q.natDegree ≤ 2 at hd
  rcases (by omega : q.natDegree = 1 ∨ q.natDegree = 2) with he|he
  · rw [he] at hq
    rw [hq,coeff_eq_zero_of_natDegree_lt (show q.natDegree < 2 by omega)] at hr
    norm_num at hr
    have hh : z = -(q.coeff 0:ℂ) := eq_neg_of_add_eq_zero_right hr
    refine ⟨z,-q.coeff 0-q.coeff 0,(-q.coeff 0)^2,hz,?_,?_⟩ <;>
      push_cast <;> rw [hh] <;> ring
  rw [he] at hq
  rw [hq,Rat.cast_one,one_mul] at hr
  let w := -(q.coeff 1:ℂ)-z
  have hw : aeval w q = 0 := by
    rw [expand q hd,hq,Rat.cast_one,one_mul]
    dsimp only [w]
    linear_combination hr
  obtain ⟨g,hg⟩ := minpoly.dvd ℚ z hz
  refine ⟨w,-q.coeff 1,q.coeff 0,?_,?_,?_⟩
  · rw [hg,map_mul,show aeval w (minpoly ℚ z) = 0 from hw,zero_mul]
  · rw [Rat.cast_neg]
    unfold w
    ring
  unfold w
  linear_combination -hr

end Sumsets.Spectra.IntegerFamily.AllRoots
