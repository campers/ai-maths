module

public import RationalPoint

/-! The rational solver either produces a witness or rules out every real witness. -/

@[expose] public section
namespace Sumsets.Spectra.Decide

structure Point where
  xs : List ℚ
  t : ℚ

def Point.list (p : Point) := p.xs ++ [p.t]

def feasible (P : ℝ → Prop) (n : ℕ) (R : List ℝ → Prop) : Prop :=
  ∃ (w : List ℝ) (t : ℝ), w.length = n ∧ P t ∧ R (w ++ [t])

def verified (P : ℝ → Prop) (n : ℕ) (R : List ℝ → Prop) : Option Point → Prop
  | none => ¬ feasible P n R
  | some p => p.xs.length = n ∧ P p.t ∧ R (real p.list)

@[simp] theorem real_list (p : Point) : real p.list = real p.xs ++ [(p.t:ℝ)] := by
  simp [real,Point.list]

theorem feasible_of_point {P : ℝ → Prop} {n : ℕ} {R : List ℝ → Prop} {p : Point}
    (h : verified P n R (some p)) : feasible P n R := by
  obtain ⟨hn,ht,hr⟩ := h
  exact ⟨real p.xs,p.t,by simpa [real] using hn,ht,by rwa [real_list] at hr⟩

namespace Row

def witness (W : ℚ) (check : ℚ → Bool) : ℕ → Row → Option Point
  | 0, S =>
    if solve W check S then some ⟨[],ceiling W (upper S)⟩ else none
  | n+1, S =>
    match next S with
    | none => none
    | some R => (witness W check n R).map fun p => ⟨pick S p.list :: p.xs,p.t⟩

variable {W : ℚ} {check : ℚ → Bool} {P : ℝ → Prop}

theorem witness_verified
    (hc : ∀ t : ℚ, check t ↔ P t) (hw : ∀ x, P x → x ≤ W)
    (up : ∀ x y, P x → x ≤ y → y ≤ W → P y) (n : ℕ) (S : Row) :
    verified P n (holds S) (witness W check n S) := by
  induction n generalizing S with
  | zero =>
    rw [witness]
    split
    next h =>
      simp only [solve,Bool.and_eq_true,hc,test_iff] at h
      exact ⟨rfl,h⟩
    next h =>
      rintro ⟨w,t,hn,ht,hs⟩
      obtain rfl := List.length_eq_zero_iff.mp hn
      exact h ((solve_iff hc hw up S).mpr ⟨t,ht,hs⟩)
  | succ n ih =>
    rw [witness]
    cases h : next S with
    | none =>
      rintro ⟨w,t,hn,ht,hs⟩
      cases w with
      | nil => simp at hn
      | cons x xs =>
        obtain ⟨R,hr,_⟩ := (next_iff S (xs++[t])).mpr ⟨x,hs⟩
        rw [h] at hr
        contradiction
    | some R =>
      change verified P (n+1) (holds S) ((witness W check n R).map fun p =>
        ⟨pick S p.list :: p.xs,p.t⟩)
      have H := ih R
      cases e : witness W check n R with
      | none =>
        rw [e] at H
        rintro ⟨w,t,hn,ht,hs⟩
        cases w with
        | nil => simp at hn
        | cons x xs =>
          obtain ⟨T,he,hr⟩ := (next_iff S (xs++[t])).mpr ⟨x,hs⟩
          rw [h] at he
          obtain rfl := Option.some.inj he
          exact H ⟨xs,t,Nat.succ.inj hn,ht,hr⟩
      | some p =>
        rw [e] at H
        obtain ⟨hn,ht,hr⟩ := H
        have hh := pick_ok (S:=S) (v:=p.list) ((next_iff S _).mp ⟨R,h,hr⟩)
        exact ⟨congrArg Nat.succ hn,ht,hh⟩

end Row

end Sumsets.Spectra.Decide
