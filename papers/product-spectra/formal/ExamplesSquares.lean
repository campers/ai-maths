module

public import ExamplesResidues

/-! The two discriminants after translating each integer interval to start at zero. -/

public section
namespace Sumsets.Spectra.IntegerFamily.Intervals

@[expose] def leftDisc (i : ℕ) := 133408753*i*i+17808221785824*i+594287136121708800
@[expose] def rightDisc (i : ℕ) := 999097*i*i+574560731228*i+74716660272187492

@[expose] def leftTests : List (ℕ × ℕ) :=
  [(5,15), (17,13), (19,13), (31,13), (37,12), (41,12), (43,12), (47,12), (59,12), (61,12),
   (67,11), (71,11), (73,11), (79,11), (83,11), (89,11), (97,11), (101,11), (107,11), (113,11)]

@[expose] def rightTests : List (ℕ × ℕ) :=
  [(5,13), (7,13), (13,12), (17,11), (19,11), (23,11), (29,11), (31,10),
   (37,10), (41,10), (43,10), (47,10), (53,10), (59,9), (61,9), (71,9)]

set_option maxHeartbeats 4000000 in
theorem survivors_left : survivors leftDisc 130222 leftTests = 1 <<< 85950 := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem survivors_right : survivors rightDisc 29735 rightTests = 0 := by decide +kernel

private theorem one_bit {k i : ℕ} (h : (1 <<< k).testBit i) : i = k := by
  rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,decide_eq_true_eq] at h
  exact h.symm

theorem only_left {i u : ℕ} (hi : i < 130222) (hu : leftDisc i = u*u) : i = 85950 := by
  have h := retained hi (f:=leftDisc) (by intro p; simp [leftDisc,Nat.add_mod,Nat.mul_mod]) hu leftTests
  rw [survivors_left] at h
  exact one_bit h

theorem none_right {i u : ℕ} (hi : i < 29735) (hu : rightDisc i = u*u) : False := by
  have h := retained hi (f:=rightDisc) (by intro p; simp [rightDisc,Nat.add_mod,Nat.mul_mod]) hu rightTests
  simp [survivors_right] at h

end Sumsets.Spectra.IntegerFamily.Intervals
