module

public import RationalWitness

/-! Add violated constraints in small batches. A bounded number of refinements is enough because the fallback solves the full projection. -/

@[expose] public section
namespace Sumsets.Spectra.Decide

namespace Row

def missed (S : Row) (p : Point) : Row :=
  S.filter fun f => decide (f.rat p.list < 0)

theorem checked (S : Row) (p : Point) (h : (missed S p).isEmpty) :
    holds S (real p.list) := by
  intro f hf
  by_contra! hn
  have he : f.rat p.list < 0 := by
    rw [← Form.cast_rat] at hn
    exact_mod_cast hn
  have hm : f ∈ missed S p := List.mem_filter.mpr ⟨hf,decide_eq_true he⟩
  rw [List.isEmpty_iff.mp h] at hm
  contradiction

def batch (sub : Row → Option Point) (S : Row) : ℕ → Row → Option Point
  | 0, _ => sub S
  | k+1, T =>
    match sub T with
    | none => none
    | some p =>
      let bad := missed S p
      if bad.isEmpty then some p else batch sub S k (bad.take 2 ++ T)

variable {P : ℝ → Prop} {n : ℕ} {sub : Row → Option Point}

theorem batch_verified (hv : ∀ S, verified P n (holds S) (sub S))
    (S : Row) (k : ℕ) (T : Row) (h : ∀ v, holds S v → holds T v) :
    verified P n (holds S) (batch sub S k T) := by
  induction k generalizing T with
  | zero => exact hv S
  | succ k ih =>
    have hs := hv T
    rw [batch]
    cases e : sub T with
    | none =>
      rw [e] at hs
      rintro ⟨w,t,hl,ht,he⟩
      exact hs ⟨w,t,hl,ht,h _ he⟩
    | some p =>
      rw [e] at hs
      change verified P n (holds S) (if (missed S p).isEmpty then some p else
        batch sub S k ((missed S p).take 2 ++ T))
      split
      next hc =>
        obtain ⟨hl,ht,_⟩ := hs
        exact ⟨hl,ht,checked _ _ hc⟩
      apply ih
      intro v hx
      rw [holds,List.forall_mem_append]
      exact ⟨fun f hf => hx _ (List.mem_filter.mp (List.mem_of_mem_take hf)).1,h _ hx⟩

/-- Substitute a known pivot or use all the inequalities for a short projection. -/
def projected (sub : Row → Option Point) (S : Row) : Option Point :=
  let A := elim S
  if A.length < 14 || (pivot S).isSome then (compact A).bind sub else batch sub A 20 (fixed S)

theorem projected_verified (hv : ∀ S, verified P n (holds S) (sub S)) (S : Row) :
    verified P n (holds (elim S)) (projected sub S) := by
  unfold projected
  dsimp only
  split
  · cases h : compact (elim S) with
    | none =>
      rintro ⟨w,t,_,_,hw⟩
      obtain ⟨R,he,_⟩ := (compact_iff _ _).mpr hw
      rw [h] at he
      contradiction
    | some R =>
      have hh : holds (elim S) = holds R := by
        funext v
        apply propext
        rw [← compact_iff,h]
        simp [allows]
      rw [hh]
      exact hv R
  apply batch_verified hv
  intro v h
  obtain ⟨x,hx⟩ := (elim_iff S v).mp h
  exact ((split S x v).mp hx).1

def obtainPoint (W : ℚ) (check : ℚ → Bool) : ℕ → Row → Option Point
  | 0, S => witness W check 0 S
  | n+1, S =>
    (projected (obtainPoint W check n) S).map fun p => ⟨pick S p.list::p.xs,p.t⟩

theorem obtain_verified {W : ℚ} {check : ℚ → Bool}
    (hc : ∀ t : ℚ, check t ↔ P t) (hw : ∀ x, P x → x ≤ W)
    (up : ∀ x y, P x → x ≤ y → y ≤ W → P y) (n : ℕ) (S : Row) :
    verified P n (holds S) (obtainPoint W check n S) := by
  induction n generalizing S with
  | zero => exact witness_verified hc hw up 0 S
  | succ n ih =>
    have h := projected_verified ih S
    rw [obtainPoint]
    cases e : projected (obtainPoint W check n) S with
    | none =>
      rw [e] at h
      rintro ⟨w,t,hw',ht,hh⟩
      obtain ⟨x,xs,rfl⟩ := List.exists_of_length_succ w hw'
      exact h ⟨xs,t,Nat.succ.inj hw',ht,(elim_iff S _).mpr ⟨x,hh⟩⟩
    | some p =>
      rw [e] at h
      obtain ⟨hn,ht,hh⟩ := h
      exact ⟨congrArg Nat.succ hn,ht,pick_ok ((elim_iff S _).mp hh)⟩

end Row

end Sumsets.Spectra.Decide
