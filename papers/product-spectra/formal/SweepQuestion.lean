module

public import SpectrumEliminateQuestion

/-! Field degrees of the geometric dimensions in the five rows of §12. -/

public section
namespace Sumsets.Spectra.IntegerFamily.Certificates

@[expose] def FieldDegrees : Prop :=
  ∀ N : ℕ, 66822 ≤ N → N ≤ 93879802 →
    exponent N = if N = 152772 then 1
      else if N ≤ 226778 then 2
      else if N ≤ 1069105 then 4
      else if N ≤ 4837053 then 6
      else if N ≤ 21412541 then 8
      else 10

@[expose] def OnlyRational : Prop :=
  ∀ N : ℕ, 66822 ≤ N → N ≤ 93879802 →
    ((∃ q : ℚ, (q:ℝ) = dim N) ↔ N = 152772)

end Sumsets.Spectra.IntegerFamily.Certificates
