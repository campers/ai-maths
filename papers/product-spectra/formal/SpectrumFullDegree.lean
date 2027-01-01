module

public import SpectrumLeading

/-! Degree n+1 in lowest terms, for both parities of the index in (18). -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.AllDegrees
open Polynomial Sumsets.Spectra.Three Sumsets.Spectra.Three.Family


variable {m n : ℕ} {a b : ℚ}

theorem extra (h : Top (A n) m a) (g : Top (B n) m b) :
    Top ((1+X)*Z n-C (13/4)*X*B n) (m+1) (-a-5/4*b) := by
  rw [add_mul,one_mul,mul_assoc (C (13/4)) X]
  have hz := top_Z h g
  convert (hz.up.add hz.step).sub (g.step.scale (13/4)) using 1
  ring

theorem even_degrees (m : ℕ) :
    (U (2*m)).natDegree = 2*m+1 ∧ (V (2*m)).natDegree = 2*m := by
  obtain ⟨a,r,ha,hr,h,g⟩ := even_top m
  have h₁ : -a-5/4*(a*r) ≠ 0 := by
    rw [show -a-5/4*(a*r) = -a*(1+5/4*r) by ring]
    exact mul_ne_zero (neg_ne_zero.mpr ha) (by linarith only [hr])
  have h₂ : 2*(a*r)-a ≠ 0 := by
    rw [show 2*(a*r)-a = a*(2*r-1) by ring]
    exact mul_ne_zero ha (by linarith only [hr])
  unfold U V
  rw [h.mul_degree (extra h g) ha h₁,
    g.mul_degree (top_Z h g) (mul_ne_zero ha (by linarith only [hr])) h₂]
  omega

theorem odd_degrees (m : ℕ) :
    (U (2*m+1)).natDegree ≤ 2*m+1+1 ∧ (V (2*m+1)).natDegree = 2*m+1+1 := by
  obtain ⟨a,r,ha,_,h,g⟩ := even_top m
  have h' : Top (A (2*m+1)) m (2*(a*r)-a) := by rw [A_next]; exact top_Z h g
  have g' := next_B h g
  constructor
  · apply natDegree_mul_le.trans
    exact (Nat.add_le_add h'.le (extra h'.up g').le).trans (by omega)
  have hz : Top (Z (2*m+1)) (m+1) (-4*a) := by
    rw [← A_next]; exact (twice h g).1
  unfold V
  rw [g'.mul_degree hz (mul_ne_zero (by norm_num) ha) (mul_ne_zero (by norm_num) ha)]
  omega

theorem profile (n : ℕ) :
    max (U n).natDegree (V n).natDegree = n+1 ∧ n ≤ (V n).natDegree := by
  rcases Nat.even_or_odd' n with ⟨m,h|h⟩
  · rw [h,(even_degrees m).1,(even_degrees m).2,max_eq_left (Nat.le_succ _)]
    exact ⟨rfl,le_rfl⟩
  rw [h,(odd_degrees m).2,max_eq_right (odd_degrees m).1]
  exact ⟨rfl,Nat.le_succ _⟩

theorem reduced : Reduced :=
  fun n => ⟨reduced_pair n,V_ne n,(profile n).1⟩

end Sumsets.Spectra.AllDegrees
