module

public import SpectrumElevenTable

/-! From the first sixty squares after k = 4 to all the indices missed by the test at five. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Progression

theorem eleven_period (a b : L) (k : ℕ) :
    pair (zeta a b) (k+64) = pair (zeta a b) (k+4) := by
  induction k with
  | zero => exact (all_checks a b).1
  | succ k ih =>
    rw [Nat.succ_add,Nat.succ_add]
    conv_lhs => rw [pair,ih]
    conv_rhs => rw [pair]

theorem eleven_avoid {k : ℕ} (h : 1 ≤ k) (hk : ¬admissible k) (a b : L) :
    test a b k ≠ 0 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hl : k < 64
    · unfold admissible at hk
      let i : Fin 5 := ⟨k/12,by omega⟩
      let j : Fin 3 := ⟨(k%12-4)/3,by omega⟩
      have he : k = 4+12*i.val+3*j.val := by dsimp [i,j]; omega
      rw [he]
      exact (all_checks a b).2 i j
    have hk' : ¬admissible (k-60) := by unfold admissible at *; omega
    have he : pair (zeta a b) k = pair (zeta a b) (k-60) := by
      simpa only [show k-64+64=k by omega,show k-64+4=k-60 by omega]
        using eleven_period a b (k-64)
    have hv : test a b k = test a b (k-60) := by simp only [test,he]
    rw [hv]
    exact ih _ (by omega) (by omega) hk'

end Sumsets.Spectra.IntegerFamily.Progression
