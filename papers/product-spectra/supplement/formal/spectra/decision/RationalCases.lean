module

public import RationalBlocks

/-! Collect all linear clauses before searching. Bound variables come before the free coordinates. -/

@[expose] public section
namespace Sumsets.Spectra.Decide

structure Cases where
  vars : ℕ
  clauses : Matrix

namespace Cases

def holds (C : Cases) (v : List ℝ) : Prop :=
  ∃ w : List ℝ, w.length = C.vars ∧ Matrix.holds C.clauses (w++v)

def atom (f g : Form) : Cases := ⟨0,[[g.sub f]]⟩

def pair (op : Matrix → Matrix → Matrix) (A B : Cases) : Cases :=
  ⟨A.vars+B.vars,op (Matrix.pad A.vars B.vars A.clauses) (Matrix.pad 0 A.vars B.clauses)⟩

def conj := pair (· ++ ·)

def disj := pair Matrix.join

def equal (f g : Form) : Cases := conj (atom f g) (atom g f)

def reduce (C : Cases) : Cases := ⟨C.vars+1,C.clauses⟩

def all {α : Type} (L : List α) (f : α → Cases) : Cases :=
  L.foldr (fun a C => conj (f a) C) ⟨0,[]⟩

def any {α : Type} (L : List α) (f : α → Cases) : Cases :=
  L.foldr (fun a C => disj (f a) C) ⟨0,[[]]⟩

def solve (W : ℚ) (check : ℚ → Bool) (C : Cases) :=
  Matrix.solve W check C.vars C.clauses

variable (A B : Cases) (f g : Form) (v : List ℝ)

@[simp] theorem atom_iff :
    (atom f g).holds v ↔ f.atPoint v ≤ g.atPoint v := by
  simp [holds,atom,Matrix.holds,Matrix.met,sub_nonneg]

theorem pair_iff (op : Matrix → Matrix → Matrix) (p : Prop → Prop → Prop)
    (h : ∀ S T z, Matrix.holds (op S T) z ↔ p (Matrix.holds S z) (Matrix.holds T z)) :
    (pair op A B).holds v ↔
      ∃ x y : List ℝ, x.length = A.vars ∧ y.length = B.vars ∧
        p (Matrix.holds A.clauses (x++v)) (Matrix.holds B.clauses (y++v)) := by
  have go (x y : List ℝ) (hx : x.length = A.vars) (hy : y.length = B.vars) :
      Matrix.holds (pair op A B).clauses ((x++y)++v) ↔
        p (Matrix.holds A.clauses (x++v)) (Matrix.holds B.clauses (y++v)) := by
    rw [List.append_assoc]
    simp only [pair,h,← hx,← hy,Matrix.pad_correct]
    exact iff_of_eq (congrArg _ (propext (Matrix.pad_correct B.clauses [] x (y++v))))
  constructor
  · rintro ⟨w,hw,ha⟩
    change w.length = A.vars+B.vars at hw
    have hx : (w.take A.vars).length = A.vars := by simp [hw]
    have hy : (w.drop A.vars).length = B.vars := by simp [hw]
    exact ⟨_,_,hx,hy,(go _ _ hx hy).mp (by rwa [List.take_append_drop])⟩
  rintro ⟨x,y,hx,hy,hp⟩
  exact ⟨x++y,by simp [hx,hy,pair],(go _ _ hx hy).mpr hp⟩

@[simp] theorem conj_iff :
    (conj A B).holds v ↔ A.holds v ∧ B.holds v := by
  rw [conj,pair_iff A B v _ And Matrix.append_iff]
  exact ⟨fun ⟨x,y,hx,hy,hp,hq⟩ => ⟨⟨x,hx,hp⟩,⟨y,hy,hq⟩⟩,
    fun ⟨⟨x,hx,hp⟩,⟨y,hy,hq⟩⟩ => ⟨x,y,hx,hy,hp,hq⟩⟩

@[simp] theorem disj_iff :
    (disj A B).holds v ↔ A.holds v ∨ B.holds v := by
  rw [disj,pair_iff A B v _ Or Matrix.join_iff]
  constructor
  · rintro ⟨x,y,hx,hy,hp|hq⟩
    · exact .inl ⟨x,hx,hp⟩
    exact .inr ⟨y,hy,hq⟩
  rintro (⟨x,hx,hp⟩|⟨y,hy,hq⟩)
  · exact ⟨x,List.replicate B.vars 0,hx,by simp,.inl hp⟩
  exact ⟨List.replicate A.vars 0,y,by simp,hy,.inr hq⟩

@[simp] theorem equal_iff :
    (equal f g).holds v ↔ f.atPoint v = g.atPoint v := by
  simp [equal,le_antisymm_iff]

@[simp] theorem reduce_iff : A.reduce.holds v ↔ ∃ x : ℝ, A.holds (x::v) := by
  constructor
  · rintro ⟨w,hw,h⟩
    change w.length = A.vars + 1 at hw
    have hh : w ≠ [] := by rintro rfl; simp at hw
    refine ⟨w.getLast hh,w.dropLast,by simp [hw],?_⟩
    change Matrix.holds A.clauses (w++v) at h
    rw [← List.singleton_append,← List.append_assoc,List.dropLast_append_getLast hh]
    exact h
  rintro ⟨x,w,hw,h⟩
  exact ⟨w++[x],by simp [reduce,hw],by simpa [reduce] using h⟩

variable {α : Type} (L : List α) (F : α → Cases)

@[simp] theorem all_iff : (all L F).holds v ↔ ∀ a ∈ L, (F a).holds v := by
  induction L with
  | nil => simp [all,holds,Matrix.holds]
  | cons a l ih =>
    change (conj (F a) (all l F)).holds v ↔ _
    rw [conj_iff,ih,List.forall_mem_cons]

@[simp] theorem any_iff : (any L F).holds v ↔ ∃ a ∈ L, (F a).holds v := by
  induction L with
  | nil => simp [any,holds,Matrix.holds,Matrix.met]
  | cons a l ih =>
    change (disj (F a) (any l F)).holds v ↔ _
    rw [disj_iff,ih,List.exists_mem_cons_iff]

theorem solve_iff {W : ℚ} {check : ℚ → Bool} {P : ℝ → Prop}
    (hc : ∀ t : ℚ, check t ↔ P t) (hw : ∀ x, P x → x ≤ W)
    (up : ∀ x y, P x → x ≤ y → y ≤ W → P y) :
    A.solve W check ↔ ∃ t : ℝ, P t ∧ A.holds [t] := by
  rw [solve,Matrix.solve_iff hc hw up]
  exact ⟨fun ⟨w,t,hn,ht,ha⟩ => ⟨t,ht,w,hn,ha⟩,
    fun ⟨t,ht,w,hn,ha⟩ => ⟨w,t,hn,ht,ha⟩⟩

end Cases

end Sumsets.Spectra.Decide
