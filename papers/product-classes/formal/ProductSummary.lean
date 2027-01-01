module

public import ProductTargets
public import ProductSize
public import ProductPacking
public import ProductProfiles
public import ProductChord
public import ProductSharp

/-! Membership, exceptional targets, individual factors and simultaneous exponent pairs. -/

public section
noncomputable section
open Set
open scoped Pointwise ENNReal MeasureTheory
namespace Sumsets

theorem product_theorems :
    (Agreement ∧ ProductCriterion ∧ ProductAgreement ∧ ProblemFive ∧ ProductClassification ∧
    SharpFamily ∧ LocalProducts ∧ CommonProducts ∧ ThreeFactors) ∧
    (ExactWindows ∧ TargetSpectrum ∧ InfiniteTargets ∧
    (∀ w : ℝ, 2 ≤ w → μH[2/w] (Exact w \ UniversalProducts) = 0)) ∧
    FactorSpectrum ∧ PackingSpectrum ∧ CompactTail ∧ CompleteProfiles ∧ UniformCriterion ∧ UniformBounds ∧
    RealiseLines ∧ TwoRows ∧ SevenCutoffs ∧ ChordRestriction ∧ PairOnly ∧
    {x : ℝ | Liouville x} * {x : ℝ | Liouville x} = {z | z ≠ 0} :=
  ⟨product_result,product_targets,MulGrid.factor_spectrum,MulGrid.packing_spectrum,
    MulGrid.compact_tail,MulGrid.complete_profiles,
    MulGrid.uniform_criterion,MulGrid.uniform_bounds,MulGrid.realise_lines,
    MulGrid.two_rows,MulGrid.seven_cutoffs,MulGrid.chord_restriction,MulGrid.pair_only,
    MulGrid.two_liouville⟩

end Sumsets
