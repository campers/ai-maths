module

public import BackwardProof
public import ProductIndex

/-! Write the exceptional count using exactly the products evaluated at the full terminal rates. -/

public section
noncomputable section
open Set
namespace Sumsets.Spectra.IntegerFamily.Inverse
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {d e θ φ c N : ℝ} {n i : ℕ}

open Distribution

theorem eligible {M : ℕ} (h : 66822 ≤ M) :
    fits M n ↔ 1 ≤ n ∧ P n (cOf M) ≤ qOf M := by
  rw [fits_iff h]
  apply and_congr_right
  intro hn
  rw [product_time (large (show (66822:ℝ) ≤ M by exact_mod_cast h)).1 hn]

/-- Equation (26) with one selected index for all cutoffs. -/
theorem index_count (h : Distribution.Count) :
    ∃ k : ℕ → ℕ,
      (∀ M : ℕ, 66822 ≤ M →
        IsGreatest {i : ℕ | 1 ≤ i ∧ P i (cOf M) ≤ qOf M} (k M) ∧
        qOf M < P (k M + 1) (cOf M) ∧ 0 < fieldDegree M ∧ fieldDegree M ≤ 2*k M) ∧
      ∃ b : ℝ, 0 < b ∧ ∀ Y : ℕ, 2 ≤ Y →
        (((Finset.Icc 66822 Y).filter (fun M => fieldDegree M ≠ 2*k M)).card : ℝ) ≤
        b * Real.sqrt Y * (Real.log Y)^4 := by
  obtain ⟨k,hk,hc⟩ := indexed h
  refine ⟨k,?_,hc⟩
  intro M hM
  have ha := ((hk M hM).1 _).mpr rfl
  refine ⟨⟨(eligible hM).mp ha.1,fun i hi => ha.2 _ ((eligible hM).mpr hi)⟩,?_,(hk M hM).2⟩
  by_contra! hp
  exact Nat.not_succ_le_self (k M) (ha.2 _ ((eligible hM).mpr ⟨by omega,hp⟩))

end Sumsets.Spectra.IntegerFamily.Inverse
