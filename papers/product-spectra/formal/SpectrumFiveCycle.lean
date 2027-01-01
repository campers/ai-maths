module

public import SpectrumFive

/-! After the first four squares the coefficient pair repeats with period twelve. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Progression

theorem regular (z : E) (k : ℕ) : pair z (k+16) = pair z (k+4) := by
  induction k with
  | zero => exact period z.re z.im
  | succ k ih =>
    rw [Nat.succ_add,Nat.succ_add]
    conv_lhs => rw [pair,ih]
    conv_rhs => rw [pair]

theorem avoidance {k : ℕ} (h : admissible k) (z : E) : value z k ≠ 0 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k < 16
    · exact table ⟨k,hk⟩ h.1 h.2.1 h.2.2.1 h.2.2.2 z.re z.im
    have h' : admissible (k-12) := by unfold admissible at *; omega
    have he : pair z k = pair z (k-12) := by
      simpa only [show k-16+16=k by omega,show k-16+4=k-12 by omega] using regular z (k-16)
    have hv : value z k = value z (k-12) := by unfold value; rw [he]
    rw [hv]
    exact ih _ (by omega) h'

end Sumsets.Spectra.IntegerFamily.Progression
