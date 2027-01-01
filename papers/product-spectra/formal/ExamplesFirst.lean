module

public import ExamplesFirstQuestion
public import ExamplesDiscriminants

/-! The only degree drop at index one is at the rational value exhibited in §12. -/

public section
namespace Sumsets.Spectra.IntegerFamily.Intervals

theorem first_degrees : FirstDegrees := by
  intro N hN hu
  by_cases he : N = 152772
  · rw [ite_eq_left he,he,exponent,dim,fibre,Nat.cast_ofNat]
    exact exception.2.2.1
  rw [ite_eq_right he]
  rcases lt_or_ge N 197044 with hl|hl
  · have h := (first_five.1.1 N hN hl).2
    obtain ⟨hp,hb⟩ := h.2.2
    by_contra hn
    obtain ⟨u,hq⟩ := left_square hN h (by omega)
    have := only_left (by omega) hq
    omega
  have h := (first_five.1.2 N hl hu).2
  obtain ⟨hp,hb⟩ := h.2.2
  by_contra hn
  obtain ⟨u,hq⟩ := right_square hl h (by omega)
  exact none_right (by omega) hq

end Sumsets.Spectra.IntegerFamily.Intervals
