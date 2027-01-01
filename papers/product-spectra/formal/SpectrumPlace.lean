module

public import SpectrumDistributionWindowsQuestion
public import SpectrumWidthCount

/-! Every large real partner lies between consecutive left endpoints. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Intervals
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {N M A B d e c b x y t a : ℝ} {i j n m : ℕ}

theorem boundaries (hn : 2 ≤ n) :
    second.ell^n ≤ start n ∧ start n ≤ 100000*second.ell^n :=
  partner_bounds (first_edge hn).1 (first_edge hn).2.1

theorem later (hn : 2 ≤ n) (hm : n ≤ m) : start n ≤ start m := by
  induction m, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ m h ih =>
    have h' := hn.trans h
    exact ih.trans ((first_lt h').trans (last_lt h')).le

theorem place (hm : 2 ≤ m) (hx : start m ≤ x) :
    ∃ n : ℕ, m ≤ n ∧ start n ≤ x ∧ x < start (n+1) := by
  have hall : ∃ j : ℕ, m ≤ j ∧ x < start (j+1) := by
    obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt x ell_gt
    exact ⟨m+j,by omega,hj.trans_le ((pow_le_pow_right₀ ell_gt.le
      (by omega : j ≤ m+j+1)).trans (boundaries (by omega)).1)⟩
  classical
  let n := Nat.find hall
  have hn : m ≤ n ∧ x < start (n+1) := Nat.find_spec hall
  refine ⟨n,hn.1,?_,hn.2⟩
  rcases hn.1.eq_or_lt with he|h
  · rwa [← he]
  by_contra! hl
  have hp : m ≤ n-1 ∧ x < start (n-1+1) := ⟨by omega,by rwa [Nat.sub_add_cancel (by omega)]⟩
  exact (Nat.find_min hall (show n-1 < n by omega)) hp

theorem timespan (hn : 2 ≤ n) (hl : start n ≤ x) (hu : x < start (n+1)) :
    second.ell^n ≤ x ∧ x ≤ 500000*second.ell^n := by
  refine ⟨(boundaries hn).1.trans hl,(hu.le.trans (boundaries (by omega)).2).trans ?_⟩
  rw [pow_succ',← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by rw [ell_value];norm_num) (pow_pos ell_pos _).le

theorem eventual_place {P : ℝ → Prop}
    (h : ∀ᶠ n in atTop, ∀ x ∈ Ico (start n) (start (n+1)), P x) :
    ∀ᶠ x in atTop, P x := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop (start (max m 2))] with x hx
  obtain ⟨n,hn,hl,hu⟩ := place (le_max_right _ _) hx
  exact hm n ((le_max_left _ _).trans hn) x ⟨hl,hu⟩

end Sumsets.Spectra.IntegerFamily.Intervals
