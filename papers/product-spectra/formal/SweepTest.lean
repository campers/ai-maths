module

public import Mathlib.Data.Nat.ModEq

/-! Natural-number computations for a binomial certificate. -/

public section
namespace Sumsets.Spectra.IntegerFamily.Certificates

abbrev Triple := ℤ × ℤ × ℤ

@[expose] def radix : ℕ := 1 <<< 448

/-- The coefficient in degree zero is stored first. -/
@[expose] def packed (code : ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => code%65536 + radix * packed (code/65536) d

@[expose] def reduced (p t : ℕ) (a : Triple) : ℕ :=
  ((a.1 + (a.2.1 + a.2.2 * (t:ℤ)) * t) % (p:ℤ)).toNat

@[expose] def atBase (p t x : ℕ) : List Triple → ℕ
  | [] => 0
  | c::l => reduced p t c + x*atBase p t x l

@[expose] def multiples (p x : ℕ) : ℕ → Bool
  | 0 => true
  | d+1 => (x%radix%p == 0) && multiples p (x/radix) d

@[expose] def checkOne (coeffs : List Triple) (d start p g record : ℕ) : Bool :=
  let t := (start + record%65536)%p
  let code := record/65536
  let y := packed code d
  let s := atBase p t y coeffs % (radix^d-g)
  (atBase p t 0 coeffs != 0) &&
    (code/65536%65536%p != 0) && multiples p s d

end Sumsets.Spectra.IntegerFamily.Certificates
