module

public import SpectrumTransitionSize

/-! The last complete interval gives a lower bound for the count through any large integer. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Intervals
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {N M A B d e c b x y t a : ℝ} {i j n m : ℕ}

open Classical

variable {Y : ℕ}

theorem previous_inside (hn : 2 ≤ n) (hy : start (n+1) ≤ Y) :
    inside n ⊆ transitions Y := by
  intro p hp
  obtain ⟨hs,ht⟩ := (inside_iff hn p).mp hp
  have h₁ : 0 < p := by exact_mod_cast ((finish_nonneg hn).trans_lt hs)
  have h₂ : p ≤ Y := by exact_mod_cast (ht.le.trans hy)
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h₁,h₂⟩,n,hn,hp⟩

theorem through_upper (hn : 1 ≤ n) (hy : (Y:ℝ) < start (n+1)) :
    ((transitions Y).card:ℝ) ≤ total n := by
  have h : transitions Y ⊆ (Finset.range (n+1)).biUnion inside := by
    intro p hp
    obtain ⟨h₁,j,hj,hp⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr ?_,hp⟩
    have ht := ((first_lt hj).trans ((inside_iff hj _).mp hp).1).trans_le
      (show (p:ℝ) ≤ Y by exact_mod_cast (Finset.mem_Icc.mp h₁).2)
    by_contra! he
    have hs : start (n+1) ≤ start j := by
      exact later (by omega) he
    exact (ht.trans hy).not_ge hs
  unfold total
  exact_mod_cast (Finset.card_le_card h).trans Finset.card_biUnion_le

theorem through :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n in atTop, ∀ Y : ℕ, (Y:ℝ) ∈ Ico (start n) (start (n+1)) →
      c*speed n ≤ (transitions Y).card ∧ ((transitions Y).card:ℝ) ≤ C*speed n := by
  let g := second.ell/rho
  have hg : 0 < g := zero_lt_one.trans ell_rho
  have hp := constants.1
  obtain ⟨C,hC,h⟩ := total_upper
  obtain ⟨m,hm⟩ := eventually_atTop.1 inside_bounds
  refine ⟨slope/2/(2*g),C,by positivity,hC,?_⟩
  filter_upwards [h,eventually_ge_atTop (m+3)] with n hu hn Y hy
  refine ⟨?_,(through_upper (by omega) hy.2).trans hu⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hd := Finset.card_le_card (previous_inside (by omega : 2 ≤ j) hy.1)
  have hs : speed (j+1) ≤ 2*g*speed j := speed_upper (by omega)
  refine (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ slope/2/(2*g))).trans ?_
  rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  exact (hm j (by omega)).1.trans (by exact_mod_cast hd)

end Sumsets.Spectra.IntegerFamily.Intervals
