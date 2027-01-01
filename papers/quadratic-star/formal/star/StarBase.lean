module

public import Mathlib.Algebra.Ring.Defs

/-!
Nine quadrics. All calculations in this project use the same coordinate
labels, including the two copies at the ends of the diagonal.
-/

@[expose] public section
namespace StarExample

inductive Coord where
  | e | a | b | c | d | z | w | t
  deriving DecidableEq, Repr

inductive Rel where
  | ab | cd | bz | cz | aw | dw | zw | ae | be
  deriving DecidableEq, Repr

def eqs {R : Type*} [CommRing R] (x : Coord → R) : Rel → R
  | .ab => x .a * x .b
  | .cd => x .c * x .d
  | .bz => x .b * x .z
  | .cz => x .c * x .z
  | .aw => x .a * x .w
  | .dw => x .d * x .w
  | .zw => x .z * x .w
  | .ae => x .a * x .e - x .t * x .z
  | .be => x .b * x .e - x .t * x .w

end StarExample
