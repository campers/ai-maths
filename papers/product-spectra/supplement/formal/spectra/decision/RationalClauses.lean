module

public import RationalWitness

/-! Group the linear inequalities by clause and extract the mandatory ones. -/

@[expose] public section
namespace Sumsets.Spectra.Decide

abbrev Matrix := List Row

namespace Matrix

def met (C : Row) (v : List ℝ) := ∃ f ∈ C, 0 ≤ f.atPoint v

def holds (A : Matrix) (v : List ℝ) := ∀ C ∈ A, met C v

def bad (p : Point) (C : Row) : Bool :=
  !(C.any fun f => decide (0 ≤ f.rat p.list))

def fixed : Matrix → Row
  | [] => []
  | [f]::A => f :: fixed A
  | _::A => fixed A

def pending : Matrix → Matrix
  | [] => []
  | [_]::A => pending A
  | C::A => C :: pending A

theorem bad_iff (p : Point) (C : Row) : ¬bad p C = true ↔ met C (real p.list) := by
  have h (f : Form) : 0 ≤ f.rat p.list ↔ 0 ≤ f.atPoint (real p.list) := by
    rw [← Form.cast_rat]
    norm_cast
  simp [bad,h,met]

@[simp] theorem cons_iff (C : Row) (A : Matrix) (v : List ℝ) :
    holds (C::A) v ↔ met C v ∧ holds A v := List.forall_mem_cons

@[simp] theorem single_iff (f : Form) (v : List ℝ) :
    met [f] v ↔ 0 ≤ f.atPoint v := by simp [met]

theorem separate (A : Matrix) (v : List ℝ) :
    Row.holds (fixed A) v ∧ holds (pending A) v ↔ holds A v := by
  induction A with
  | nil => simp [fixed,pending,Row.holds,holds]
  | cons C A ih =>
    rw [cons_iff,← ih]
    match C with
    | [f] => rw [fixed,pending,Row.cons_iff,single_iff,and_assoc]
    | [] => rw [fixed,pending,cons_iff,and_left_comm] <;> simp
    | _::_::_ => rw [fixed,pending,cons_iff,and_left_comm] <;> simp

theorem insert_iff {C : Row} {A : Matrix} (h : C ∈ A) (v : List ℝ) :
    holds A v ↔ met C v ∧ holds (A.erase C) v := by
  rw [← cons_iff,holds,holds]
  exact forall_congr' fun E => imp_congr_left (show E ∈ A ↔ E ∈ C :: A.erase C from (List.perm_cons_erase h).mem_iff)

theorem branch (P : ℝ → Prop) (n : ℕ) (S : Row) (A : Matrix) {C : Row} (h : C ∈ A) :
    (∃ f ∈ C, feasible P n (fun v => Row.holds (f::S) v ∧ holds (A.erase C) v)) ↔
    feasible P n (fun v => Row.holds S v ∧ holds A v) := by
  constructor
  · rintro ⟨f,hf,w,t,hn,ht,hs,ha⟩
    obtain ⟨hl,hr⟩ := (Row.cons_iff _ _ _).mp hs
    exact ⟨w,t,hn,ht,hr,(insert_iff h _).mpr ⟨⟨f,hf,hl⟩,ha⟩⟩
  rintro ⟨w,t,hn,ht,hs,ha⟩
  obtain ⟨⟨f,hf,hl⟩,hr⟩ := (insert_iff h _).mp ha
  exact ⟨f,hf,w,t,hn,ht,(Row.cons_iff _ _ _).mpr ⟨hl,hs⟩,hr⟩

end Matrix

end Sumsets.Spectra.Decide
