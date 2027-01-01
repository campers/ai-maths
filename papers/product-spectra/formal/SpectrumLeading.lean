module

public import SpectrumReduced

/-! Two steps of the recurrence increase both degrees by one. The ratio of the two leading coefficients increases by 3/2. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.AllDegrees
open Polynomial Sumsets.Spectra.Three Sumsets.Spectra.Three.Family


/-- A specified coefficient together with the vanishing of all higher coefficients. -/
structure Top (p : ℚ[X]) (m : ℕ) (a : ℚ) : Prop where
  le : p.natDegree ≤ m
  at_m : p.coeff m = a

variable {p q : ℚ[X]} {m n : ℕ} {a b : ℚ}

theorem Top.exact_degree (h : Top p m a) (ha : a ≠ 0) : p.natDegree = m :=
  natDegree_eq_of_le_of_coeff_ne_zero h.le (h.at_m.trans_ne ha)

theorem Top.nonzero (h : Top p m a) (ha : a ≠ 0) : p ≠ 0 := by
  intro he
  exact ha (by rw [← h.at_m,he,coeff_zero])

theorem Top.mul_degree (h : Top p m a) (g : Top q n b) (ha : a ≠ 0) (hb : b ≠ 0) :
    (p*q).natDegree = m+n := by
  rw [natDegree_mul (h.nonzero ha) (g.nonzero hb),h.exact_degree ha,g.exact_degree hb]

theorem Top.up (h : Top p m a) : Top p (m+1) 0 :=
  ⟨Nat.le_succ_of_le h.le,coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le h.le)⟩

theorem Top.scale (h : Top p m a) (b : ℚ) : Top (C b*p) m (b*a) :=
  ⟨(natDegree_C_mul_le _ _).trans h.le,by rw [coeff_C_mul,h.at_m]⟩

theorem Top.step (h : Top p m a) : Top (X*p) (m+1) a := by
  refine ⟨natDegree_mul_le.trans ?_, by rw [coeff_X_mul,h.at_m]⟩
  rw [natDegree_X,add_comm]
  exact Nat.succ_le_succ h.le

theorem Top.add (h : Top p m a) (g : Top q m b) : Top (p+q) m (a+b) :=
  ⟨(natDegree_add_le _ _).trans (max_le h.le g.le),by rw [coeff_add,h.at_m,g.at_m]⟩

theorem Top.sub (h : Top p m a) (g : Top q m b) : Top (p-q) m (a-b) :=
  ⟨(natDegree_sub_le _ _).trans (max_le h.le g.le),by rw [coeff_sub,h.at_m,g.at_m]⟩

theorem top_Z (h : Top (A n) m a) (g : Top (B n) m b) : Top (Z n) m (2*b-a) :=
  (g.scale 2).sub h

theorem next_B (h : Top (A n) m a) (g : Top (B n) m b) :
    Top (B (n+1)) (m+1) (-2*a) := by
  rw [B_next,mul_assoc (C 2) X]
  simpa only [zero_sub,neg_mul] using ((top_Z h g).scale 2).up.sub (h.step.scale 2)

theorem twice (h : Top (A n) m a) (g : Top (B n) m b) :
    Top (A (n+1+1)) (m+1) (-4*a) ∧ Top (B (n+1+1)) (m+1) (-6*a-4*b) := by
  have ha : Top (A (n+1)) m (2*b-a) := by rw [A_next]; exact top_Z h g
  have hz : Top (Z (n+1)) (m+1) (-4*a) := by
    convert top_Z ha.up (next_B h g) using 1
    ring
  rw [A_next (n+1), B_next (n+1),mul_assoc (C 2) X]
  refine ⟨hz,?_⟩
  convert (hz.scale 2).sub (ha.step.scale 2) using 1
  ring

theorem even_top (m : ℕ) : ∃ a r : ℚ, a ≠ 0 ∧ 1 < r ∧
    Top (A (2*m)) m a ∧ Top (B (2*m)) m (a*r) := by
  induction m with
  | zero =>
    refine ⟨53,60/53,by norm_num,by norm_num,?_,?_⟩ <;>
      constructor <;> norm_num [A,B,AB]
  | succ m ih =>
    obtain ⟨a,r,ha,hr,h,g⟩ := ih
    rw [show 2*(m+1) = 2*m+1+1 by omega]
    refine ⟨-4*a,r+3/2,mul_ne_zero (by norm_num) ha,by linarith only [hr],(twice h g).1,?_⟩
    convert (twice h g).2 using 1
    ring

end Sumsets.Spectra.AllDegrees
