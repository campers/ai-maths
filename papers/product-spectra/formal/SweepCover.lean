module

public import SweepRecord
public import SweepMasks

/-! A certified pattern has a checked root for every class it removes. -/

public section
namespace Sumsets.Spectra.IntegerFamily.Certificates

@[expose] def Safe (l : List Triple) (d start : ℕ) (a : Pattern) : Prop :=
  ∀ i, ¬sufficient l d start i → avoids i a

variable {d start p k g m i w : ℕ} {l : List Triple} {ms : List Pattern}

theorem certify (rs : List ℕ) (hp : p.Prime) (hu' : p ≤ 65536)
    (hd : 2 ≤ d) (hu : d ≤ 10) (hl : l.length ≤ d+1)
    (ht : cycleTest d p g) (hv : rs.all (checkOne l d start p g))
    (hm : m = unmarked p rs) : Safe l d start (p,k,m) := by
  intro i hn
  rw [hm]
  by_contra h
  obtain ⟨r,hr,he⟩ := unmarked_entry hp.pos h
  exact hn (single hp hu' hd hu hl ht (List.all_eq_true.mp hv _ hr) he)

theorem cover (h : Covered ms 0 w) (hs : ∀ a ∈ ms, Safe l d start a)
    (hi : i < w) : sufficient l d start i := by
  by_contra hn
  exact h i (Nat.zero_le _) hi (fun a ha => hs a ha i hn)

end Sumsets.Spectra.IntegerFamily.Certificates
