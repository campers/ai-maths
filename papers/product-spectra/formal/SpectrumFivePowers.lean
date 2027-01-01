module

public import SpectrumFiveCycle
public import SpectrumPlaneMaps

/-! The finite recurrence computes the original column at every power of two. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Progression
open Sumsets.Spectra.IntegerFamily.Distribution

theorem twice {R : Type*} [CommRing R] (z : R) (f : ℕ → R) (h : ∀ n : ℕ, f (n+2)=z*f (n+1)-(14-2*z)*f n)
    (k t : ℕ) :
    f (t+2^k) = (pair z k).1*f (t+1)+(pair z k).2*f t := by
  induction k generalizing t with
  | zero => simp [pair]
  | succ k ih =>
    rw [pow_succ,mul_two,← add_assoc,ih,show t+2^k+1=t+1+2^k by omega,ih,ih,h,pair]
    simp only
    ring

theorem recurrence {R : Type*} [CommRing R] (a b z : R) (n : ℕ) :
    (grow a b z (n+2)).1 = z*(grow a b z (n+1)).1-(14-2*z)*(grow a b z n).1 ∧
    (grow a b z (n+2)).2 = z*(grow a b z (n+1)).2-(14-2*z)*(grow a b z n).2 := by
  simp only [grow]
  constructor <;> ring

theorem column_mod (z : E) (k : ℕ) :
    grow 587 1276 z (2^k) =
      (4*(pair z k).1+2*(pair z k).2,(3*z+1)*(pair z k).1+(pair z k).2) := by
  have l := twice z (fun n => (grow 587 1276 z n).1)
    (fun n => (recurrence _ _ _ n).1) k 0
  have r := twice z (fun n => (grow 587 1276 z n).2)
    (fun n => (recurrence _ _ _ n).2) k 0
  simp only [zero_add,grow,show (587:E)=2 by decide +kernel,
    show (1276:E)=1 by decide +kernel] at l r ⊢
  apply Prod.ext
  · rw [l,show (1:E)-2=4 by decide]
    simp only
    ring
  have he : (z-15)*2+(z+1)*(1:E)=3*z+1 := by rw [show (15:E)=0 by decide]; ring
  rw [r,he]
  simp only
  ring

theorem mod_test {k : ℕ} (h : admissible k) (z : E) : pol false (2^k) z 3 ≠ 0 := by
  rw [pol,ite_eq_right (by decide),column_mod]
  have hv := avoidance h z
  simp only [value,line,coeff₀,show (144:E)=4 by decide] at hv ⊢
  convert hv using 2
  ring

end Sumsets.Spectra.IntegerFamily.Progression
