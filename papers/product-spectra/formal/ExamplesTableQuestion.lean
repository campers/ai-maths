module

public import SpectrumEliminateQuestion

/-! The five rows of integer boundaries in §12. -/

public section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Intervals
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

noncomputable section
open Polynomial

/-- The selected value is a root of the named degree 2n polynomial in (25). -/
@[expose] def equationAt (N n : ℕ) (a b r : ℚ) : Prop :=
  let c : ℚ := 36/((N:ℚ)-6)
  let P := equation a b r c n
  P.natDegree = 2*n ∧ aeval (variableZ (dim N)) P = 0 ∧ 0 < exponent N ∧ exponent N ≤ 2*n

/-- The first and second ranges both include their first integer. The extra
jump in the second range still gives an equation of degree 2n. -/
@[expose] def row (n L M R : ℕ) : Prop :=
  (∀ N : ℕ, L ≤ N → N < M →
    Drive second (dim N) (cOf N) 1 n ∧ equationAt N n 587 1276 0) ∧
  ∀ N : ℕ, M ≤ N → N ≤ R →
    (∃ θ ∈ Ioo (0:ℝ) 1, Drive second (dim N) (cOf N) θ (n+1)) ∧
    equationAt N n 1 8 (shift (36/((N:ℚ)-6)) n)

/-- The common input to the two degree calculations in §12. -/
@[expose] def FirstFive : Prop :=
  row 1 66822 197044 226778 ∧
  row 2 226779 987917 1069105 ∧
  row 3 1069106 4658579 4837053 ∧
  row 4 4837054 21078834 21412541 ∧
  row 5 21412542 93313039 93879802

end

end Sumsets.Spectra.IntegerFamily.Intervals
