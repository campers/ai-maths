module

public import SpectrumEleven

/-! Each row compares two states and tests the fifteen remaining indices for each of eleven monic quadratics. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Progression

set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

theorem check0 : ∀ b : L, check 0 b := by decide +kernel
theorem check1 : ∀ b : L, check 1 b := by decide +kernel
theorem check2 : ∀ b : L, check 2 b := by decide +kernel
theorem check3 : ∀ b : L, check 3 b := by decide +kernel
theorem check4 : ∀ b : L, check 4 b := by decide +kernel
theorem check5 : ∀ b : L, check 5 b := by decide +kernel
theorem check6 : ∀ b : L, check 6 b := by decide +kernel
theorem check7 : ∀ b : L, check 7 b := by decide +kernel
theorem check8 : ∀ b : L, check 8 b := by decide +kernel
theorem check9 : ∀ b : L, check 9 b := by decide +kernel
theorem check10 : ∀ b : L, check 10 b := by decide +kernel

theorem all_checks (a b : L) : check a b := by
  have ha : a.val < 11 := ZMod.val_lt a
  rw [← ZMod.natCast_zmod_val a]
  interval_cases a.val
  · exact check0 b
  · exact check1 b
  · exact check2 b
  · exact check3 b
  · exact check4 b
  · exact check5 b
  · exact check6 b
  · exact check7 b
  · exact check8 b
  · exact check9 b
  · exact check10 b

end Sumsets.Spectra.IntegerFamily.Progression
