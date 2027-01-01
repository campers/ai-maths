module

public import SpectrumPlaneBoundsQuestion
public import Mathlib.Algebra.MvPolynomial.CommRing

/-! Coefficient growth under multiplication, with no loss for a shift by a monomial. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Distribution
open MvPolynomial


/-- Control the size of the coefficients after multiplying by an arbitrary polynomial. -/
structure Bound (p : Plane) (d A : ℕ) : Prop where
  degree : p.totalDegree ≤ d
  action : ∀ (q : Plane) (B : ℕ), (∀ i, (q.coeff i).natAbs ≤ B) →
    ∀ i, ((p*q).coeff i).natAbs ≤ A*B

variable {p q : Plane} {d e A B : ℕ}

theorem Bound.coefficient (h : Bound p d A) : maxCoeff p ≤ A := by
  apply Finset.sup_le
  intro i _
  have hq : ∀ j, ((1:Plane).coeff j).natAbs ≤ 1 := by
    intro j
    rw [coeff_one]
    split <;> simp
  simpa using h.action 1 1 hq i

theorem Bound.mono (h : Bound p d A) (hd : d ≤ e) (ha : A ≤ B) : Bound p e B :=
  ⟨h.degree.trans hd, fun f k hf i => (h.action f k hf i).trans (Nat.mul_le_mul_right _ ha)⟩

theorem Bound.nat (a : ℕ) : Bound a 0 a := by
  rw [← C_eq_natCast]
  refine ⟨by rw [totalDegree_C],?_⟩
  intro f k hf i
  rw [coeff_C_mul,Int.natAbs_mul,Int.natAbs_natCast]
  exact Nat.mul_le_mul_left _ (hf i)

theorem Bound.var (i : Fin 2) : Bound (X i) 1 1 := by
  refine ⟨by rw [totalDegree_X],?_⟩
  intro f k hf j
  rw [coeff_X_mul',one_mul]
  split
  · exact hf _
  simp

theorem Bound.add (h : Bound p d A) (g : Bound q e B) : Bound (p+q) (max d e) (A+B) := by
  refine ⟨(totalDegree_add _ _).trans (max_le_max h.degree g.degree),?_⟩
  intro f k hf i
  simp only [add_mul,AddMonoidAlgebra.coeff_add,add_apply]
  exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (h.action _ _ hf i) (g.action _ _ hf i))

theorem Bound.sub (h : Bound p d A) (g : Bound q e B) : Bound (p-q) (max d e) (A+B) := by
  refine ⟨(totalDegree_sub _ _).trans (max_le_max h.degree g.degree),?_⟩
  intro f k hf i
  simp only [sub_mul,AddMonoidAlgebra.coeff_sub,sub_apply,add_mul]
  exact (Int.natAbs_sub_le _ _).trans (Nat.add_le_add (h.action _ _ hf i) (g.action _ _ hf i))

theorem Bound.mul (h : Bound p d A) (g : Bound q e B) : Bound (p*q) (d+e) (A*B) := by
  refine ⟨(totalDegree_mul _ _).trans (Nat.add_le_add h.degree g.degree),?_⟩
  intro f k hf i
  rw [mul_assoc,mul_assoc]
  exact h.action (q*f) (B*k) (g.action _ _ hf) i

theorem Bound.pow (h : Bound p d A) (m : ℕ) : Bound (p^m) (m*d) (A^m) := by
  induction m with
  | zero => simpa using Bound.nat 1
  | succ m ih =>
    rw [pow_succ,Nat.succ_mul,pow_succ]
    exact ih.mul h

end Sumsets.Spectra.IntegerFamily.Distribution
