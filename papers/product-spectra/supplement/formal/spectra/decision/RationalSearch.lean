module

public import RationalClauses
public import RationalRelax

/-! Branch only on a clause the linear witness fails. Every branch has fewer outstanding clauses. -/

@[expose] public section
namespace Sumsets.Spectra.Decide

namespace Matrix

def search (W : ℚ) (check : ℚ → Bool) (n : ℕ) : ℕ → Row → Matrix → Bool
  | 0, S, _ => (Row.obtainPoint W check n S).isSome
  | k+1, S, A =>
    match Row.obtainPoint W check n S with
    | none => false
    | some p =>
      match A.find? (bad p) with
      | none => true
      | some C => C.any fun f => search W check n k (f::S) (A.erase C)

def solve (W : ℚ) (check : ℚ → Bool) (n : ℕ) (A : Matrix) : Bool :=
  let L := pending A
  search W check n L.length (fixed A) L

variable {W : ℚ} {check : ℚ → Bool} {P : ℝ → Prop}

theorem search_iff
    (hc : ∀ t : ℚ, check t ↔ P t) (hw : ∀ x, P x → x ≤ W)
    (up : ∀ x y, P x → x ≤ y → y ≤ W → P y)
    (n k : ℕ) (S : Row) (A : Matrix) (hl : A.length ≤ k) :
    search W check n k S A ↔ feasible P n (fun v => Row.holds S v ∧ holds A v) := by
  have miss {S : Row} {A : Matrix} (h : ¬ feasible P n (Row.holds S)) :
      ¬ feasible P n (fun v => Row.holds S v ∧ holds A v) := by
    rintro ⟨w,t,hn,ht,hs,_⟩
    exact h ⟨w,t,hn,ht,hs⟩
  have yes {S : Row} {A : Matrix} {p : Point}
      (h : verified P n (Row.holds S) (some p)) (ha : holds A (real p.list)) :
      feasible P n (fun v => Row.holds S v ∧ holds A v) := by
    obtain ⟨hh,ht,hs⟩ := h
    exact feasible_of_point (p:=p) ⟨hh,ht,hs,ha⟩
  induction k generalizing S A with
  | zero =>
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hl)
    rw [search]
    have h := Row.obtain_verified hc hw up n S
    cases e : Row.obtainPoint W check n S with
    | none =>
      rw [e] at h
      exact iff_of_false Bool.false_ne_true (miss h)
    | some p =>
      rw [e] at h
      exact iff_of_true rfl (yes h (by simp [holds]))
  | succ k ih =>
    rw [search]
    have h := Row.obtain_verified hc hw up n S
    cases e : Row.obtainPoint W check n S with
    | none =>
      rw [e] at h
      exact iff_of_false Bool.false_ne_true (miss h)
    | some p =>
      rw [e] at h
      change (match A.find? (bad p) with
        | none => true
        | some C => C.any fun f => search W check n k (f::S) (A.erase C)) = true ↔ _
      cases hA : A.find? (bad p) with
      | none =>
        exact iff_of_true rfl (yes h (fun C hm =>
          (bad_iff p C).mp (List.find?_eq_none.mp hA C hm)))
      | some C =>
        have hm := List.mem_of_find?_eq_some hA
        have he : (A.erase C).length ≤ k := by rw [List.length_erase_of_mem hm]; omega
        change (C.any fun f => search W check n k (f::S) (A.erase C)) = true ↔ _
        rw [List.any_eq_true,← branch P n S A hm]
        exact exists_congr fun f => and_congr_right fun _ => ih _ _ he

theorem solve_iff
    (hc : ∀ t : ℚ, check t ↔ P t) (hw : ∀ x, P x → x ≤ W)
    (up : ∀ x y, P x → x ≤ y → y ≤ W → P y)
    (n : ℕ) (A : Matrix) :
    solve W check n A ↔ feasible P n (holds A) := by
  rw [solve,search_iff hc hw up n _ _ _ le_rfl]
  simp only [feasible,separate]

end Matrix

end Sumsets.Spectra.Decide
