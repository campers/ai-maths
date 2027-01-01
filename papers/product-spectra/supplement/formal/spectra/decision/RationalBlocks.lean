module

public import RationalSearch

/-! Insert an unused block of coordinates. This allows separate existential witnesses on both sides of a connective. -/

@[expose] public section
namespace Sumsets.Spectra.Decide

namespace Form

def raiseBy : ℕ → Form → Form
  | 0, f => f
  | n+1, f => (raiseBy n f).weaken

def pad : ℕ → ℕ → Form → Form
  | 0, n, f => raiseBy n f
  | _+1, _, lit q => lit q
  | k+1, n, term a f => term a (pad k n f)

theorem raise_correct (f : Form) (y v : List ℝ) :
    (f.raiseBy y.length).atPoint (y++v) = f.atPoint v := by
  induction y with
  | nil => rfl
  | cons a y ih => simp only [List.length_cons,raiseBy,List.cons_append,weaken_val,ih]

theorem pad_correct (f : Form) (x y v : List ℝ) :
    (f.pad x.length y.length).atPoint (x++(y++v)) = f.atPoint (x++v) := by
  induction x generalizing f with
  | nil => exact raise_correct f _ _
  | cons a x ih =>
    cases f with
    | lit q => simp [pad]
    | term b f => simp only [List.length_cons,pad,List.cons_append,atPoint,ih]

end Form

namespace Matrix

def pad (m n : ℕ) (A : Matrix) : Matrix := A.map (List.map (Form.pad m n))

theorem pad_correct (A : Matrix) (x y v : List ℝ) :
    holds (pad x.length y.length A) (x++(y++v)) ↔ holds A (x++v) := by
  rw [holds,pad,List.forall_mem_map,holds]
  refine forall_congr' fun C => forall_congr' fun _ => ?_
  constructor
  · rintro ⟨g,hg,h⟩
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
    exact ⟨f,hf,by rwa [Form.pad_correct] at h⟩
  rintro ⟨f,hf,h⟩
  exact ⟨_,List.mem_map.mpr ⟨f,hf,rfl⟩,by rwa [Form.pad_correct]⟩

def join (A B : Matrix) : Matrix :=
  A.flatMap fun C => B.map (C ++ ·)

theorem join_iff (A B : Matrix) (v : List ℝ) :
    holds (join A B) v ↔ holds A v ∨ holds B v := by
  simp only [holds,join,List.forall_mem_flatMap,List.forall_mem_map]
  constructor
  · intro h
    by_cases hA : ∀ C ∈ A, met C v
    · exact .inl hA
    right
    push Not at hA
    obtain ⟨C,hC,hf⟩ := hA
    intro D hD
    obtain ⟨f,hg,he⟩ := h C hC D hD
    rcases List.mem_append.mp hg with h₁|h₂
    · exact False.elim (hf ⟨f,h₁,he⟩)
    exact ⟨f,h₂,he⟩
  rintro (h|h) C hC D hD
  · obtain ⟨f,hg,he⟩ := h C hC
    exact ⟨f,List.mem_append.mpr (.inl hg),he⟩
  obtain ⟨f,hg,he⟩ := h D hD
  exact ⟨f,List.mem_append.mpr (.inr hg),he⟩

theorem append_iff (A B : Matrix) (v : List ℝ) :
    holds (A ++ B) v ↔ holds A v ∧ holds B v := List.forall_mem_append

end Matrix

end Sumsets.Spectra.Decide
