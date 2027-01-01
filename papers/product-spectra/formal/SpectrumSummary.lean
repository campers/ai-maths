module

public import SpectrumLinear
public import SpectrumRatios
public import SpectrumJoint
public import SpectrumSolve
public import SpectrumGaps
public import SpectrumTheoremTwo
public import SpectrumTheoremOne
public import SpectrumGeneric
public import SpectrumInputSize
public import SpectrumDensityLimit
public import SpectrumThreePrimes
public import SpectrumSevenCount
public import SpectrumTransitionCount
public import SpectrumOscillation

/-! Results checked for the joint uniform-exponent problem. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra
open Sumsets.MulGrid

/-- The individual dimensions from the example in §4. -/
theorem separate_values :
    size (one 4 2 (3/7)) (13/55) ∧ size (one 4 3 (1/6)) (7/25) := by
  constructor
  · convert one_size (show (1:ℝ) ≤ 2 by norm_num) (show (2:ℝ) < 4 by norm_num)
      (show (0:ℝ) ≤ 3/7 by norm_num) (by norm_num) using 1
    norm_num [value,cost]
  · convert one_size (show (1:ℝ) ≤ 3 by norm_num) (show (3:ℝ) < 4 by norm_num)
      (show (0:ℝ) ≤ 1/6 by norm_num) (by norm_num) using 1
    norm_num [value,cost]

theorem pair_checks :
    (two 4 2 3 (3/7) (1/6)).Nonempty ∧
    ¬(two 4 2 3 (3/7) 0).Nonempty ∧
    ¬(two 4 2 3 (3/7) (1/4)).Nonempty := by
  simp only [pair_test 4 2 3 (3/7) _ (by norm_num) (by norm_num) (by norm_num)]
  norm_num

theorem joint_example : JointExample :=
  ⟨Example.joint_size,separate_values.1,separate_values.2,by norm_num,Example.joint_local⟩

theorem spectrum_results :
    OneValue ∧ RationalOne ∧ CommonSlope ∧ PairTest ∧ Realisation ∧ DimensionLower ∧ LocalLower ∧
      Variational ∧ JointExample ∧ Duo.PairFormula ∧ Duo.PairRational ∧ Duo.Evaluation ∧
      Duo.Decision ∧ Many.VisitLimits ∧ Many.Counts ∧ Many.FiniteTest ∧ Bands.Gaps ∧
      Alg.Persistence ∧ Alg.AlgebraicDimension ∧ Three.Criterion ∧ Degrees.Quadratics ∧
      Degrees.PartnerRule ∧ Degrees.FamilyLink ∧ Degrees.PartnerDegrees ∧
      Pencil.LargePrimes ∧ Pencil.Dense ∧ AllDegrees.Reduced ∧
      AllDegrees.DenseDegrees ∧ AllDegrees.EveryDegree ∧ Finite.TheoremOne ∧
      Three.Interpolation ∧ IntegerFamily.Exception ∧ IntegerFamily.AllReal ∧
      IntegerFamily.Increasing ∧ IntegerFamily.PowerLaw ∧ IntegerFamily.Upper ∧
      IntegerFamily.Growth ∧ IntegerFamily.Sharp ∧ IntegerFamily.Unconditional ∧
      IntegerFamily.Distribution.Generic ∧
      IntegerFamily.Distribution.InputSize ∧
      IntegerFamily.Distribution.drops 152772 ∧ IntegerFamily.Distribution.Conditional ∧
      IntegerFamily.Progression.ExactBands ∧ IntegerFamily.Progression.EveryBand ∧
      IntegerFamily.AllRoots.UniformHeight ∧ IntegerFamily.AllRoots.SmallRoots ∧
      IntegerFamily.AllRoots.SmallExceptions ∧ IntegerFamily.AllRoots.LargeFactors ∧
      IntegerFamily.AllRoots.SevenClasses ∧ IntegerFamily.AllRoots.SevenCount ∧
      IntegerFamily.Intervals.TwoIntervals ∧
      IntegerFamily.Intervals.EndpointLaw ∧
      IntegerFamily.Intervals.WidthLaw ∧
      IntegerFamily.Intervals.WidthCount ∧
      IntegerFamily.Intervals.TransitionCount ∧
      IntegerFamily.Intervals.Oscillation :=
  ⟨one_value, rational_one, common_slope, pair_test, realisation, dimension_lower, local_lower,
    variational, joint_example, Duo.pair_formula, Duo.pair_rational, Duo.evaluation, Duo.decision,
    Many.visit_limits, Many.counts, Many.finite_test, Bands.gaps,
    Alg.persistence, Alg.algebraic_dimension, Three.criterion,
    Degrees.quadratics, Degrees.partner_rule, Degrees.family_link, Degrees.partner_degrees,
    Pencil.large_primes, Pencil.dense, AllDegrees.reduced,
    AllDegrees.dense_degrees, AllDegrees.every_degree, Finite.theorem_one,
    Three.interpolation, IntegerFamily.exception, IntegerFamily.all_real,
    IntegerFamily.increasing, IntegerFamily.power_law, IntegerFamily.upper, IntegerFamily.growth, IntegerFamily.sharp,
    IntegerFamily.unconditional,
    IntegerFamily.Distribution.generic_irred,
    IntegerFamily.Distribution.input_size,
    IntegerFamily.Distribution.rational_drop, IntegerFamily.Distribution.conditional,
    IntegerFamily.Progression.exact_bands, IntegerFamily.Progression.every_band,
    IntegerFamily.AllRoots.uniform_height, IntegerFamily.AllRoots.small_roots,
    IntegerFamily.AllRoots.small_exceptions, IntegerFamily.Binary.large_factors,
    IntegerFamily.AllRoots.seven_classes, IntegerFamily.AllRoots.seven_count,
    IntegerFamily.Intervals.two_intervals,
    IntegerFamily.Intervals.endpoint_law,
    IntegerFamily.Intervals.width_law,
    IntegerFamily.Intervals.width_count,
    IntegerFamily.Intervals.transition_count,
    IntegerFamily.Intervals.oscillation⟩

end Sumsets.Spectra
