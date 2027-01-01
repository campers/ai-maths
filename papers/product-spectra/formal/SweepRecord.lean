module

public import SweepGauss
public import SweepReduction

/-! Every accepted residue has a genuine root with a full Frobenius orbit. -/

public section
namespace Sumsets.Spectra.IntegerFamily.Certificates
open Polynomial

/-- The preliminary degree equality is proved separately for each of the eight families. -/
@[expose] def sufficient (l : List Triple) (d start i : ℕ) : Prop :=
  let P := integral (start+i) l
  P.natDegree = d → Irreducible (P.map (algebraMap ℤ ℚ))

variable {d start p g r i : ℕ} {l : List Triple}

theorem single (hp : p.Prime) (hu' : p ≤ 65536)
    (hd : 2 ≤ d) (hu : d ≤ 10) (hl : l.length ≤ d+1)
    (ht : cycleTest d p g) (h : checkOne l d start p g r)
    (hi : r%65536 = i%p) : sufficient l d start i := by
  have : Fact p.Prime := ⟨hp⟩
  have hg : g < p := by
    have h' := ht
    rw [cycleTest,Bool.and_eq_true,decide_eq_true_eq] at h'
    exact h'.1.2.2.2.1
  let t := (start+r%65536)%p
  let code := r/65536
  have he : t ≡ start+i [MOD p] := by
    change ((start+r%65536)%p)%p = (start+i)%p
    rw [hi,Nat.mod_mod,Nat.add_mod_mod]
  change ((atBase p t 0 l != 0) && (code/65536%65536%p != 0) &&
    multiples p (atBase p t (packed code d) l % (radix^d-g)) d) = true at h
  simp only [Bool.and_eq_true,bne_iff_ne] at h
  intro hdeg
  apply modular_root (h:=unpack code d) hdeg ht
  · rw [unpack_coeff hd]
    exact h.1.2
  · exact (unpack_degree _ _).trans_lt (by omega)
  · intro K _ _ y hy
    rw [integral_mod hp.pos he]
    exact root_mod hd hu hp.pos hu' hg hl h.2 y hy
  · intro K _ _
    rw [integral_mod hp.pos he]
    exact nonzero_mod hp.pos h.1.1

end Sumsets.Spectra.IntegerFamily.Certificates
