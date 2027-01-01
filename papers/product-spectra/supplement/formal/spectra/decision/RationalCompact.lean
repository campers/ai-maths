module

public import RationalNormal

/-! Retain the tightest inequality at a fixed slope. Reject an infeasible constant as soon as it appears. -/

@[expose] public section
namespace Sumsets.Spectra.Decide

namespace Row

def tighten (f : Form) : Row → Row
  | [] => [f]
  | g::gs =>
    if f.profile = g.profile then
      if f.origin ≤ g.origin then f::gs else g::gs
    else g :: tighten f gs

@[simp] theorem cons_iff (f : Form) (S : Row) (v : List ℝ) :
    holds (f::S) v ↔ 0 ≤ f.atPoint v ∧ holds S v := List.forall_mem_cons

theorem tighten_iff (f : Form) (S : Row) (v : List ℝ) :
    holds (tighten f S) v ↔ 0 ≤ f.atPoint v ∧ holds S v := by
  induction S with
  | nil => exact cons_iff _ _ _
  | cons g gs ih =>
    rw [tighten]
    by_cases h : f.profile = g.profile
    · rw [ite_eq_left h]
      split
      next he =>
        rw [cons_iff,cons_iff]
        exact ⟨fun ⟨hf,hs⟩ => ⟨hf,hf.trans (Form.dominates h he v),hs⟩,
          fun ⟨hf,_,hs⟩ => ⟨hf,hs⟩⟩
      next he =>
        rw [cons_iff]
        exact ⟨fun ⟨hg,hs⟩ =>
          ⟨hg.trans (Form.dominates h.symm (le_of_not_ge he) v),hg,hs⟩,fun ht => ht.2⟩
    rw [ite_eq_right h,cons_iff,cons_iff,ih,and_left_comm]

def insert (f : Form) (S : Row) : Option Row :=
  if f.weight = 0 then
    if 0 ≤ f.origin then some S else none
  else some (tighten f.normed S)

def compact : Row → Option Row
  | [] => some []
  | f::fs => (compact fs).bind (insert f)

def allows (opt : Option Row) (v : List ℝ) := ∃ S, opt = some S ∧ holds S v

theorem insert_iff (f : Form) (S : Row) (v : List ℝ) :
    allows (insert f S) v ↔ 0 ≤ f.atPoint v ∧ holds S v := by
  unfold insert
  split
  next h =>
    rw [Form.flat v h]
    by_cases hc : 0 ≤ f.origin
    · have hr : (0:ℝ) ≤ f.origin := by exact_mod_cast hc
      simp [hc,allows,hr,-Form.origin_val]
    have hr : (f.origin : ℝ) < 0 := by exact_mod_cast lt_of_not_ge hc
    simp only [ite_eq_right hc,allows,reduceCtorEq,false_and,exists_const,hr.not_ge]
  simp [allows,tighten_iff,Form.normed_iff]

theorem compact_iff (S : Row) (v : List ℝ) :
    allows (compact S) v ↔ holds S v := by
  induction S with
  | nil => simp [compact,allows]
  | cons f fs ih =>
    rw [compact,cons_iff,← ih]
    cases compact fs with
    | none => simp [allows]
    | some A =>
      simpa [allows] using insert_iff f A v

def next (S : Row) : Option Row := compact (elim S)

theorem next_iff (S : Row) (v : List ℝ) :
    allows (next S) v ↔ ∃ x, holds S (x::v) := by
  rw [next,compact_iff,elim_iff]

end Row

end Sumsets.Spectra.Decide
