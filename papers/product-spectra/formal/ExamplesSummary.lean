module

public import ExamplesFirst
public import ExamplesFigure

/-! Certificates for Figure 1, the integer ranges and the first two degree calculations in §12. -/

public section
namespace Sumsets.Spectra.IntegerFamily.Intervals

theorem example_results : Sound ∧ FirstFive ∧ FigureOne ∧ FirstDegrees :=
  ⟨fun _ _ _ _ => enclose_ok,first_five,figure_one,first_degrees⟩

end Sumsets.Spectra.IntegerFamily.Intervals
