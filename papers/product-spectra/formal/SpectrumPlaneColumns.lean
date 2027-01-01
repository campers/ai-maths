module

public import SpectrumPlaneMaps

/-! No common zero of the columns away from seven. Direct calculations at seven and fifteen. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Distribution
open Polynomial

theorem not_both {a b z : ℂ} (hb : b ≠ 0) (hz : z ≠ 7) (m : ℕ) :
    (grow a b z m).2 = 0 → (grow a b z m).1 ≠ 0 := by
  induction m with
  | zero => exact fun e => (hb e).elim
  | succ m ih =>
    simp only [grow]
    intro h g
    have hh : 2*(z-7)*(grow a b z m).1 = 0 := by
      linear_combination h-(z+1)*g
    have h₁ := (mul_eq_zero.mp hh).resolve_left (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hz))
    exact ih ((sub_eq_zero.mp g).trans h₁) h₁

theorem at_fifteen {a b : ℂ} (hb : b ≠ 0) (m : ℕ) : (grow a b 15 m).2 ≠ 0 := by
  induction m with
  | zero => exact hb
  | succ m ih =>
    simp only [grow,sub_self,zero_mul,zero_add]
    exact mul_ne_zero (by norm_num) ih

theorem seven_formula {R : Type*} [CommRing R] (a b : R) (k : ℕ) :
    grow a b 7 (k+1) = ((b-a)*7^k,8*((b-a)*7^k)) := by
  induction k with
  | zero => simp only [grow,pow_zero,mul_one]; congr 1; ring
  | succ k ih =>
    rw [grow,ih,pow_succ]
    simp only
    congr 1 <;> ring

structure ColumnAt (z g j : ℂ) : Prop where
  fifteen : z = 15 → j ≠ 0
  separate : j = 0 → g ≠ 0
  seven : z = 7 → g ≠ 0 ∧ j = 8*g

theorem column_at {a b : ℂ} (hb : b ≠ 0) (hd : b-a ≠ 0) (z : ℂ) {m : ℕ}
    (hm : 1 ≤ m) : ColumnAt z (grow a b z m).1 (grow a b z m).2 := by
  have h7 : z = 7 → (grow a b z m).1 ≠ 0 ∧ (grow a b z m).2 = 8*(grow a b z m).1 := by
    rintro rfl
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
    rw [seven_formula]
    exact ⟨mul_ne_zero hd (pow_ne_zero _ (by norm_num)),rfl⟩
  refine ⟨by rintro rfl; exact at_fifteen hb m,?_,h7⟩
  by_cases h : z = 7
  · exact fun _ => (h7 h).1
  exact not_both hb h m

end Sumsets.Spectra.IntegerFamily.Distribution
