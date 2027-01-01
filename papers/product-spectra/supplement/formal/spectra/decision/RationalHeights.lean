module

public import RationalBook

/-! Every height is a maximum of finitely many linear forms. Its lower tests are disjunctions. -/

@[expose] public section
namespace Sumsets.Spectra.Decide

inductive Height where
  | start (f : Form)
  | join (h : Height) (f : Form)

namespace Height

noncomputable def read (v : List ℝ) : Height → ℝ
  | start f => f.atPoint v
  | join h f => max (h.read v) (f.atPoint v)

def extend : Height → Height
  | start f => start f.extend
  | join h f => join h.extend f.extend

def above (g : Form) : Height → Cases
  | start f => Cases.atom g f
  | join h f => (h.above g).disj (Cases.atom g f)

def atMost (g : Form) : Height → Cases
  | start f => Cases.atom f g
  | join h f => (h.atMost g).conj (Cases.atom f g)

variable (h : Height) (g : Form) (v : List ℝ) (x y : ℝ)

@[simp] theorem extend_val : h.extend.read (y::x::v) = h.read v := by
  induction h <;> simp [extend,read, *]

@[simp] theorem above_iff : (h.above g).holds v ↔ g.atPoint v ≤ h.read v := by
  induction h <;> simp [above,read,le_max_iff, *]

@[simp] theorem atMost_iff : (h.atMost g).holds v ↔ h.read v ≤ g.atPoint v := by
  induction h <;> simp [atMost,read,max_le_iff, *]

end Height

open Many

/-- All times, heights and accumulated length are divided by the final time.
The terminal ratio t itself is never scaled. -/
structure Stage where
  unit : Form
  t : Form
  p : Form
  J : Form
  V : ℚ → Height

namespace Stage

def tracks (S : Stage) (B : Book) (v : List ℝ) (u t : ℝ) (P : Entry) : Prop :=
  S.unit.atPoint v = u ∧ S.t.atPoint v = t ∧ S.p.atPoint v = u * P.p ∧
  S.J.atPoint v = u * P.J ∧ ∀ i ∈ B.I, (S.V i).read v = u * P.V i

def floors (S : Stage) (B : Book) : Cases :=
  Cases.all B.I fun i => (S.V i).above (S.p.scale (B.a i))

def extend (S : Stage) : Stage :=
  ⟨S.unit.extend,S.t.extend,S.p.extend,S.J.extend,fun i => (S.V i).extend⟩

variable {B : Book} {D : Data} {v : List ℝ} {u t : ℝ} {P : Entry} {S : Stage}

theorem tracks.extend (e : S.tracks B v u t P) (x y : ℝ) :
    S.extend.tracks B (y::x::v) u t P := by
  simpa [Stage.extend,tracks] using e

theorem tracks.floors (e : S.tracks B v u t P) (h : Matches B D) (hu : 0 < u) :
    (S.floors B).holds v ↔ P.floors D := by
  rw [Stage.floors,Cases.all_iff,Entry.floors,← h.rows]
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  rw [Height.above_iff,Form.scale_val,h.value i hi,e.2.2.2.2 i hi,e.2.2.1,mul_left_comm,
    mul_le_mul_iff_right₀ hu]

end Stage

end Sumsets.Spectra.Decide
