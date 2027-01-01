module

public import RationalCompact

/-! Recover an eliminated coordinate over a rational point in the projection. -/

@[expose] public section
namespace Sumsets.Spectra.Decide

def Form.rat : Form → List ℚ → ℚ
  | .lit q, _ => q
  | .term _ f, [] => f.rat []
  | .term a f, x::xs => a*x + f.rat xs

def real (v : List ℚ) : List ℝ := v.map fun q : ℚ => (q:ℝ)

@[simp] theorem real_cons (x : ℚ) (v : List ℚ) : real (x::v) = (x:ℝ)::real v := rfl

@[simp] theorem Form.cast_rat (f : Form) (v : List ℚ) :
    (f.rat v : ℝ) = f.atPoint (real v) := by
  induction f generalizing v with
  | lit q => rfl
  | term a f ih =>
    cases v with
    | nil => exact ih []
    | cons x xs => simp only [rat,Rat.cast_add,Rat.cast_mul,ih,real_cons,atPoint]

namespace Row

def floorMax (v : List ℚ) (q : ℚ) : Row → ℚ
  | [] => q
  | f::fs => max (f.rat v) (floorMax v q fs)

def capMin (v : List ℚ) : Row → ℚ
  | [] => 0
  | f::fs => min (f.rat v) (capMin v fs)

def pick (S : Row) (v : List ℚ) : ℚ :=
  floorMax v (capMin v (upper S)) (lower S)

theorem floorMax_spec (A : Row) (v : List ℚ) (q : ℚ) (x : ℝ) :
    (floorMax v q A : ℝ) ≤ x ↔ (q:ℝ) ≤ x ∧ ∀ f ∈ A, f.atPoint (real v) ≤ x := by
  induction A with
  | nil => simp [floorMax]
  | cons f fs ih =>
    simp only [floorMax,Rat.cast_max,max_le_iff,Form.cast_rat,ih,List.forall_mem_cons]
    tauto

theorem capMin_spec (A : Row) (v : List ℚ) :
    ∀ f ∈ A, (capMin v A : ℝ) ≤ f.atPoint (real v) := by
  induction A with
  | nil => simp
  | cons f fs ih =>
    simp only [List.forall_mem_cons,capMin,Rat.cast_min,Form.cast_rat]
    exact ⟨min_le_left _ _,fun g hg => (min_le_right _ _).trans (ih g hg)⟩

theorem pick_ok {S : Row} {v : List ℚ} (h : ∃ x, holds S (x::real v)) :
    holds S (real (pick S v::v)) := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨hz,hl,hu⟩ := (split S x _).mp hx
  rw [real_cons,split]
  refine ⟨hz,(floorMax_spec (lower S) v (capMin v (upper S)) (pick S v)).mp le_rfl |>.2,?_⟩
  intro f hf
  rw [pick,floorMax_spec]
  exact ⟨capMin_spec _ _ f hf,fun g hg => (hl g hg).trans (hu f hf)⟩

end Row

end Sumsets.Spectra.Decide
