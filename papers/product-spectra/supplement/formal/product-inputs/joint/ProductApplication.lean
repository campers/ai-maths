module

public import ProductIndex
public import SpectrumDensityLimit

public section
open Set Filter

namespace Sumsets.Spectra.IntegerFamily.Distribution

theorem apply_inputs (h : Hilbert) (z : ∀ d, boundedGRH d) : Full := by
  classical
  obtain ⟨c,d⟩ := conditional h z
  obtain ⟨B,hB,hc⟩ := c
  have hd (N : ℕ) (hn : 66822 ≤ N) : exponent N = fieldDegree N :=
    (interpretation.2 N hn).2
  refine ⟨unconditional,⟨B,hB,hc⟩,d,indexed ⟨B,hB,hc⟩,{N | drops N},B,hB,hc,d.1,?_,?_,d.2.congr' ?_⟩
  · intro N hn he
    rw [← hd N hn]
    exact fixed_error hn he
  · exact frequently_iff_neBot.mp (frequently_atTop.mpr (arbitrarily_good ⟨B,hB,hc⟩))
  · unfold Filter.EventuallyEq
    rw [eventually_inf_principal]
    filter_upwards [eventually_ge_atTop 66822] with N hn _
    rw [hd N hn]

end Sumsets.Spectra.IntegerFamily.Distribution
