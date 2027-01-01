module

public import RationalTerminal

/-! Substitute a forced value directly when a lower and an upper bound agree. -/

@[expose] public section
namespace Sumsets.Spectra.Decide

deriving instance DecidableEq for Form

namespace Row

def pivot (S : Row) : Option Form :=
  let L := lower S
  (upper S).find? (fun u => decide (u ∈ L))

def substitute (S : Row) (p : Form) : Row :=
  fixed S ++ (lower S).map (fun l => p.sub l) ++ (upper S).map (fun u => u.sub p)

def elim (S : Row) : Row :=
  match pivot S with
  | some p => substitute S p
  | none => project S

theorem substitute_iff (S : Row) (p : Form) (v : List ℝ) :
    holds (substitute S p) v ↔ holds S (p.atPoint v::v) := by
  rw [split]
  simp only [substitute,holds,List.forall_mem_append,List.forall_mem_map,Form.sub_val,
    sub_nonneg,and_assoc]

theorem elim_iff (S : Row) (v : List ℝ) :
    holds (elim S) v ↔ ∃ x, holds S (x::v) := by
  unfold elim
  split
  next p hp =>
    have hm : p ∈ upper S := List.mem_of_find?_eq_some hp
    have hl : p ∈ lower S := of_decide_eq_true (List.find?_some (p:=fun u => decide (u ∈ lower S)) hp)
    rw [substitute_iff]
    refine ⟨fun h => ⟨_,h⟩,?_⟩
    rintro ⟨x,hx⟩
    obtain ⟨_,h₁,h₂⟩ := (Row.split S x v).mp hx
    rwa [le_antisymm (h₁ p hl) (h₂ p hm)]
  exact projection S v

end Row

end Sumsets.Spectra.Decide
