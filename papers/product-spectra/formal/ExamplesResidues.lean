module

public import Mathlib.Data.Nat.ModEq

/-! Square residues for a finite interval, represented by bits of natural numbers. -/

public section
namespace Sumsets.Spectra.IntegerFamily.Intervals

/-- Union of the first n rows, each given as a natural number in binary. -/
@[expose] def collectBits (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => collectBits f n ||| f n

/-- The set of squares modulo p, with zero included. -/
@[expose] def squares (p : ℕ) : ℕ :=
  collectBits (fun j => 1 <<< (j*j%p)) p

@[expose] def block (f : ℕ → ℕ) (p : ℕ) : ℕ :=
  let b := squares p
  collectBits (fun j => if b.testBit (f j%p) then 1 <<< j else 0) p

/-- Write 2^k copies of the p-bit pattern side by side. -/
@[expose] def repeatBits (m p : ℕ) : ℕ → ℕ
  | 0 => m
  | k+1 =>
    let w := repeatBits m p k
    w ||| (w <<< (p*2^k))

/-- A bit can be cleared only by a genuine obstruction or by the range restriction. -/
@[expose] def survivors (f : ℕ → ℕ) (width : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => (1 <<< width)-1
  | (p,k)::ps =>
    let s := survivors f width ps
    if 0 < p ∧ width ≤ p*2^k then repeatBits (block f p) p k &&& s else s

variable {f : ℕ → ℕ} {j n p i m k u : ℕ}

theorem cover_bit (hj : j < n) (h : (f j).testBit i) : (collectBits f n).testBit i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [collectBits,Nat.testBit_or,Bool.or_eq_true]
    rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with he|hl
    · exact Or.inr (he ▸ h)
    exact Or.inl (ih hl)

theorem square_bit (hp : 0 < p) (x : ℕ) : (squares p).testBit (x*x%p) := by
  apply cover_bit (j:=x%p) (Nat.mod_lt x hp)
  simp [Nat.shiftLeft_eq]

theorem full_block (hp : 0 < p) (hs : f (i%p) % p = u*u%p) :
    (block f p).testBit (i%p) := by
  unfold block
  apply cover_bit (j:=i%p) (Nat.mod_lt i hp)
  simp only [hs,square_bit hp,ite_true]
  simp [Nat.shiftLeft_eq]

theorem repeat_bit (hi : i < p*2^k) (h : m.testBit (i%p)) :
    (repeatBits m p k).testBit i := by
  induction k generalizing i with
  | zero =>
    rw [pow_zero,mul_one] at hi
    rw [Nat.mod_eq_of_lt hi] at h
    exact h
  | succ k ih =>
    rw [repeatBits,Nat.testBit_or,Bool.or_eq_true]
    rcases lt_or_ge i (p*2^k) with hl|hg
    · exact Or.inl (ih hl h)
    right
    rw [Nat.testBit_shiftLeft,decide_eq_true hg,Bool.true_and]
    apply ih
    · rw [pow_succ,← mul_assoc] at hi
      omega
    have hh : (i-p*2^k)%p=i%p := by
      calc
        _ = (i-p*2^k+p*2^k)%p := by rw [Nat.add_mul_mod_self_left]
        _ = _ := by rw [Nat.sub_add_cancel hg]
    rwa [hh]

theorem retained {w : ℕ} (hi : i < w)
    (hf : ∀ p : ℕ, f (i%p)%p = f i%p) (hs : f i = u*u)
    (ps : List (ℕ × ℕ)) : (survivors f w ps).testBit i := by
  induction ps with
  | nil => simp [survivors,Nat.shiftLeft_eq,hi]
  | cons pk ps ih =>
    obtain ⟨p,k⟩ := pk
    rw [survivors]
    split
    next h =>
      rw [Nat.testBit_and,ih,Bool.and_true]
      exact repeat_bit (hi.trans_le h.2) (full_block h.1 ((hf p).trans (by rw [hs])))
    exact ih

end Sumsets.Spectra.IntegerFamily.Intervals
