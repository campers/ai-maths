module

public import ExamplesResidues

/-! Covering an interval by residue classes. Each block starts at its own offset. -/

public section
namespace Sumsets.Spectra.IntegerFamily.Certificates
open Intervals

/-- A modulus, a doubling count and a bit pattern for the remaining residues. -/
abbrev Pattern := ℕ × ℕ × ℕ

@[expose] def marked : List ℕ → ℕ
  | [] => 0
  | r::rs => (1 <<< (r%65536)) ||| marked rs

@[expose] def unmarked (p : ℕ) (rs : List ℕ) : ℕ :=
  ((1 <<< p)-1) ^^^ marked rs

@[expose] def leftOver (u w : ℕ) : List Pattern → ℕ
  | [] => (1 <<< w)-1
  | (p,k,m)::ms =>
    let s := leftOver u w ms
    if 0 < p ∧ p+w ≤ p*2^k then s &&& (repeatBits m p k >>> (u%p)) else s

@[expose] def avoids (i : ℕ) (a : Pattern) : Prop := a.2.2.testBit (i%a.1)

/-- The half-open interval has no index missing from the union. -/
@[expose] def Covered (ms : List Pattern) (u v : ℕ) : Prop :=
  ∀ i, u ≤ i → i < v → (∀ a ∈ ms, avoids i a) → False

variable {i j k p u v w : ℕ} {rs : List ℕ} {ms : List Pattern}

theorem marked_entry (h : (marked rs).testBit i) : ∃ r ∈ rs, r%65536 = i := by
  induction rs with
  | nil => simp [marked] at h
  | cons r rs ih =>
    rw [marked,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · refine ⟨r,List.mem_cons_self,?_⟩
      simpa only [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,decide_eq_true_eq] using h
    obtain ⟨x,hx,he⟩ := ih h
    exact ⟨x,List.mem_cons_of_mem _ hx,he⟩

theorem unmarked_entry (hp : 0 < p) (h : ¬avoids i (p,k,unmarked p rs)) :
    ∃ r ∈ rs, r%65536 = i%p := by
  apply marked_entry
  change ¬(unmarked p rs).testBit (i%p) at h
  simpa [unmarked,Nat.testBit_xor,Nat.shiftLeft_eq,Nat.mod_lt i hp] using h

theorem misses (hj : j < w) (h : ∀ a ∈ ms, avoids (u+j) a) :
    (leftOver u w ms).testBit j := by
  induction ms with
  | nil => simp [leftOver,Nat.shiftLeft_eq,hj]
  | cons a ms ih =>
    obtain ⟨p,k,m⟩ := a
    obtain ⟨ha,hb⟩ := List.forall_mem_cons.mp h
    rw [leftOver]
    split
    next hh =>
      rw [Nat.testBit_and,ih hb,Bool.true_and,Nat.testBit_shiftRight]
      apply repeat_bit
      · have := Nat.mod_lt u hh.1
        omega
      rw [Nat.mod_add_mod]
      exact ha
    exact ih hb

theorem segment (h : leftOver u (v-u) ms = 0) : Covered ms u v := by
  intro i hi hv ha
  have e := misses (u:=u) (w:=v-u) (j:=i-u) (by omega) (ms:=ms)
    (by rwa [Nat.add_sub_of_le hi])
  simp [h] at e

theorem join (h : Covered ms u v) (h' : Covered ms v w) : Covered ms u w := by
  intro i hi hj e
  rcases lt_or_ge i v with ht|ht
  · exact h _ hi ht e
  exact h' _ ht hj e

end Sumsets.Spectra.IntegerFamily.Certificates
