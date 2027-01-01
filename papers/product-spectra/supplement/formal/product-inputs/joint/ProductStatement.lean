module

public import ProductNatural
public import BackwardQuestion

/-! The combined comparison question contains only the mathematical definitions. -/

public section
open Set
namespace Sumsets.Spectra.IntegerFamily.Distribution

/-- Theorem 2, Proposition 8 and (26) with the products of (19). -/
@[expose] def Paper : Prop :=
  Full ∧ Inverse.PropositionEight ∧
  ∃ k : ℕ → ℕ,
    (∀ M : ℕ, 66822 ≤ M →
      IsGreatest {i : ℕ | 1 ≤ i ∧ Inverse.P i (cOf M) ≤ qOf M} (k M) ∧
      qOf M < Inverse.P (k M + 1) (cOf M) ∧ 0 < fieldDegree M ∧ fieldDegree M ≤ 2*k M) ∧
    ∃ b : ℝ, 0 < b ∧ ∀ Y : ℕ, 2 ≤ Y →
      (((Finset.Icc 66822 Y).filter (fun M => fieldDegree M ≠ 2*k M)).card : ℝ) ≤
      b * Real.sqrt Y * (Real.log Y)^4

end Sumsets.Spectra.IntegerFamily.Distribution
