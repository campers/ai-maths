module

public import SpectrumTailQuestion

/-! The dependence of the dimension on the real partner exponent. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {d e θ φ c b N : ℝ} {n j : ℕ}


/-- The constants and convergence exponent in Theorem 2. -/
@[expose] def rho : ℝ := 446120/142623
@[expose] def gamma : ℝ := Real.log rho/Real.log (414/95)

@[expose] def Increasing : Prop :=
  StrictMonoOn dim (Ici 66822) ∧ ContinuousOn dim (Ici 66822)

/-- Two-sided bounds with positive constants on the full range. -/
@[expose] def PowerLaw : Prop :=
  0 < gamma ∧ ∃ L U : ℝ, 0 < L ∧ 0 < U ∧ ∀ N : ℝ, 66822 ≤ N →
    L ≤ (65455/308473-dim N)*N^gamma ∧ (65455/308473-dim N)*N^gamma ≤ U

end Sumsets.Spectra.IntegerFamily
