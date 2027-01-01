module

public import SpectrumCosts
public import ProductInverse

/-! Code a family of branches by the unit interval, with a pointwise inverse estimate. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra
open Sumsets.Node Sumsets.MulGrid

variable {T L S U : ℕ → ℝ} {l M x d z W D : ℝ}

namespace Cut

/-- The start may be arbitrary. The final point lies in every chosen band. -/
@[expose] def Branch (z : ℝ) (T L : ℕ → ℝ) (D : ℝ) (p : ℕ → Node) : Prop :=
  1 < (p 0).Q ∧ (∀ n, z ∈ (p n).band 2) ∧
    ∀ n, Leg (p n) (p (n+1)) (T n) (L n) D

theorem encode (r : RangeBounds T L l M) (h : Costs T L S)
    (hd : 0 < d) (hm : ∀ n, d ≤ rate T S n)
    (c : Node) (hc : 1 < c.Q) :
    ∃ D : ℝ, 1 ≤ D ∧ ∃ f : Param → ℝ, SmallInverse d f ∧
      ∀ u, ∃ p : ℕ → Node, p 0 = c ∧ Branch (f u) T L D p := by
  have hm' n : (T n+1)*d ≤ 2-S n := by
    simpa only [add_comm (T n) 1] using (le_div_iff₀' (by linarith only [r.low n] :
      (0:ℝ) < 1+T n)).mp (hm n)
  have hd' : d ≤ 1 := by nlinarith only [hm' 0,h.1.1,mul_pos hd (sub_pos.mpr (r.low 0))]
  have hM := (zero_lt_one.trans r.1).trans_le r.upper
  obtain ⟨D,hD,hη,hf⟩ := families r.1 r.upper (div_pos (sub_pos.mpr r.1) hM)
  let s n (p : Node) := (hf (T n) (L n) (r.2 n).1 (r.2 n).2.1 (r.2 n).2.2 p).some
  have hN n p := (s n p).nonempty hD
  let next n (p : Node) (u : Param) :=
    ((s n p).nodes (chooseDigit (hN n p) u),rest (hN n p) u)
  let g (u : Param) : ℕ → Node × Param :=
    Nat.rec (c,u) (fun n t => next n t.1 t.2)
  let F (u : Param) (n : ℕ) := (g u n).1
  let R (u : Param) (n : ℕ) := (g u n).2
  have hleg u n : Leg (F u n) (F u (n+1)) (T n) (L n) D :=
    (s n (F u n)).step (chooseDigit (hN n (F u n)) (R u n))
  have hex (u) : (⋂ n, (F u n).band 2).Nonempty :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n => (F u n).band 2) (fun n => (hleg u n).nest)
      (fun n => ⟨(F u n).x,(F u n).band_iff.mpr (by
        have := (F u n).positive
        rw [sub_self,abs_zero]; positivity)⟩)
      (isCompact_closedBall _ _) (fun _ => Metric.isClosed_closedBall)
  choose f hmem using hex
  have hx u n := mem_iInter.mp (hmem u) n
  refine ⟨D,hD,f,?_,fun u => ⟨F u,rfl,hc,hx u,hleg u⟩⟩
  have hmono u n : c.Q^(2-S 0) ≤ (F u n).Q^(2-S n) := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact ih.trans (advance r h n (hleg u n))
  refine inverse_estimate (show 0 < 1/c.Q^(2-S 0) by have := c.positive; positivity)
    (fun n u v => F u n = F v n)
    (fun n u v => 1/(F u n).Q^(2-S n)*|(R u n).val-(R v n).val|)
    (fun _ _ => ⟨rfl,rfl⟩) ?_ ?_
  · intro n u v
    have := (F u n).positive
    have := c.positive
    exact (mul_le_of_le_one_right (by positivity) (unit_bound _ _)).trans
      (one_div_le_one_div_of_le (by positivity) (hmono u n))
  intro n u
  have hp := Family.positive (c:=F u n) (L:=L n) hD
  refine ⟨1/(2*(D*(F u n).Q^(L n))^2),by positivity,?_⟩
  intro v he
  have hv : f v ∈ (next n (F u n) (R v n)).1.band 2 := by
    rw [he]
    exact hx v (n+1)
  rw [show F v (n+1) = (next n (F u n) (R v n)).1 by rw [he],
    show R v (n+1) = (next n (F u n) (R v n)).2 by rw [he]]
  let k := hN n (F u n)
  by_cases heq : chooseDigit k (R u n) = chooseDigit k (R v n)
  · right
    change (s n (F u n)).nodes (chooseDigit k (R u n)) = (s n (F u n)).nodes
      (chooseDigit k (R v n)) ∧ _
    refine ⟨congrArg _ heq,?_⟩
    have ha := allowance_gain r h hD hη n (s n (F u n)) (chooseDigit k (R u n))
    have hq := (F u n).positive
    have hq' := ((s n (F u n)).nodes (chooseDigit k (R u n))).positive
    change 2*(1/(F u n).Q^(2-S n)*_) ≤
      1/((s n (F u n)).nodes (chooseDigit k (R u n))).Q^(2-S (n+1))*
      |(rest k (R u n)).val-(rest k (R v n)).val|
    rw [← unsplit k _ _ heq,← mul_assoc,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    field_simp
    linarith only [ha]
  exact Or.inl ((s n (F u n)).divided k hd.le hd' (hm' n) _ _ heq (hx u (n+1)) hv)

end Cut
end Sumsets.Spectra
