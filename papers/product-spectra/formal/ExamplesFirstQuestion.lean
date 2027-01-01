module

public import SpectrumEliminateQuestion

/-! Degree in the first two ranges of the table in §12. -/

public section
namespace Sumsets.Spectra.IntegerFamily.Intervals

@[expose] def FirstDegrees : Prop :=
  ∀ N : ℕ, 66822 ≤ N → N ≤ 226778 → exponent N = if N = 152772 then 1 else 2

end Sumsets.Spectra.IntegerFamily.Intervals
