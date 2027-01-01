module

public import SpectrumRational

/-! Small rational certificates for the strict example and the two zero branches. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Duo

theorem check_pair :
    ¬ ready 4 2 3 (3/7) (1/6) 0 ∧ ready 4 2 3 (3/7) (1/6) 1 ∧
    ratVisit 4 2 3 (3/7) (1/6) 1 = 19/21 ∧ ratAnswer 4 2 3 (3/7) (1/6) 1 = 23/99 ∧
    ready 4 2 3 (1/4) 0 0 ∧ ratAnswer 4 2 3 (1/4) 0 0 = 11/35 ∧
    ready 4 2 3 0 0 0 ∧ ratAnswer 4 2 3 0 0 0 = 2/5 := by
  norm_num [ready, ratHistory, ratPrefix, ratCost, ratVisit, ratValue, ratAnswer, min_def, max_def]

end Sumsets.Spectra.Duo
