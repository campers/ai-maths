module

public import SpectrumEliminateQuestion
public import SpectrumLeading

/-! Leading coefficients of the two columns, retaining the change at index one. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {a b r c : ℚ} {n k : ℕ}

open Polynomial Sumsets.Spectra.AllDegrees

theorem G_next : G a b (n+1) = J a b n-G a b n := by simp only [G,J,column]

theorem J_next : J a b (n+1) = (X-C 15)*G a b n+(X+1)*J a b n := by
  simp only [G,J,column]

theorem prod_top {p q : ℚ[X]} (h : Top p n a) (g : Top q k b) : Top (p*q) (n+k) (a*b) :=
  ⟨natDegree_mul_le.trans (Nat.add_le_add h.le g.le),
    by rw [coeff_mul_add_eq_of_natDegree_le h.le g.le,h.at_m,g.at_m]⟩

theorem const_top (r : ℚ) (hn : 0 < n) : Top (C r) n 0 := by
  have h : (C r).natDegree < n := by simpa using hn
  exact ⟨h.le,coeff_eq_zero_of_natDegree_lt h⟩

theorem column_top (a b : ℚ) (k : ℕ) :
    Top (J a b (k+1)) (k+1) (a+b) ∧ Top (G a b (k+1)) k (if k = 0 then b-a else a+b) := by
  induction k with
  | zero =>
    have ha : Top (G a b 0) 0 a := by constructor <;> simp [G,column]
    have hb : Top (J a b 0) 0 b := by constructor <;> simp [J,column]
    rw [G_next,J_next,sub_mul,add_mul,one_mul]
    refine ⟨?_,hb.sub ha⟩
    simpa using (ha.step.sub (ha.scale 15).up).add (hb.step.add hb.up)
  | succ k ih =>
    rw [G_next,J_next,sub_mul,add_mul,one_mul]
    refine ⟨?_,?_⟩
    · simpa using ((ih.2.step.sub (ih.2.scale 15).up).up).add (ih.1.step.add ih.1.up)
    simpa using ih.1.sub ih.2.up

theorem shifted_top (a b r : ℚ) (k : ℕ) :
    Top (G a b (k+1)+C r) k (if k = 0 then b-a+r else a+b) := by
  have h := (column_top a b k).2
  cases k with
  | zero =>
    have hr : Top (C r) 0 r := by constructor <;> simp
    exact h.add hr
  | succ k => simpa using h.add (const_top r (Nat.succ_pos k))

theorem line_top (c : ℚ) : Top (X+C c) 1 1 := by
  have hx : Top (X : ℚ[X]) 1 1 := by constructor <;> simp
  simpa using hx.add (const_top c one_pos)

end Sumsets.Spectra.IntegerFamily
