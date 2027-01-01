module

public import ExamplesFigureQuestion
public import ExamplesEncloseRational

/-! All 61 ordinates in Figure 1, checked to the ten displayed decimal places. -/

public section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Intervals
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

@[expose] def checkSample (p : ℕ × ℕ) : Bool :=
  let (N,m) := p
  let n := if N < 197044 then 1 else if N < 987917 then 2 else 3
  enclose n N (m/10^10) (((m:ℚ)+1)/10^10)

set_option maxHeartbeats 4500000 in
theorem figures : samples.all checkSample := by decide +kernel

theorem sample_ok {p : ℕ × ℕ} (h : checkSample p) : reading p.1 p.2 := by
  obtain ⟨N,m⟩ := p
  simp only [checkSample] at h
  simpa [reading] using enclose_ok h

theorem figure_one : FigureOne := by
  exact ⟨by decide,fun p h => sample_ok (List.all_eq_true.mp figures p h)⟩

end Sumsets.Spectra.IntegerFamily.Intervals
