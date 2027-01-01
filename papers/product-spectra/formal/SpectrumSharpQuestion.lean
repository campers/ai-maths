module

public import SpectrumGrowthQuestion

/-! The unconditional limit superior in Theorem 2. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees


/-- Full-branch intervals indexed by powers of two, restricted to one residue class. -/
@[expose] def band (N m : ℕ) : Prop :=
  (∃ i : ℕ, N = 6+8*(2*i+1)) ∧
  2*(414/95:ℝ)^m < qOf N ∧ qOf N ≤ 3*(414/95:ℝ)^m

/-- The upper limit and its near-attainment, with natural logarithms. -/
@[expose] def Sharp : Prop :=
  (∀ᶠ k : ℕ in atTop, ∃ N : ℕ, band N (2*2^k)) ∧
  (∀ᶠ k : ℕ in atTop, ∀ N : ℕ, band N (2*2^k) →
    2*(2*2^k-1) ≤ exponent N ∧ exponent N ≤ 2*(2*2^k)) ∧
  limsup (fun N : ℕ => (exponent N:ℝ)/Real.log N) atTop = 2/Real.log (414/95)

end Sumsets.Spectra.IntegerFamily
