module

public import SpectrumBandSteps

/-! The complete parameter set in (13), including the isolated endpoint and all intervening gaps. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Bands
open Sumsets.Spectra.Many

variable {c t u w : ℝ} {F : Family} {P R : Entry} {m k : ℕ}


theorem reaches (F : Family) : F.data.E.Nonempty ↔ ∃ k, left F.c k ≤ 1 ∧ 1 ≤ right F.c k := by
  refine ⟨middle,?_⟩
  rintro ⟨k,hl,hr⟩
  exact realises (reach hl hr le_rfl)

theorem point (ht : 0 < t) (k : ℕ) :
    left (1/t) k ≤ 1 ∧ 1 ≤ right (1/t) k ↔
      (3:ℝ)^k ≤ t ∧ t ≤ (13*3^k-3)/8 := by
  rw [left,right,div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ ht,le_div_iff₀ ht]
  simp

theorem low (hk : 1 ≤ k) : (3:ℝ) ≤ 3^k := by
  simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 3 by norm_num) hk

theorem band_iff : band t ↔ 5/4 ≤ t ∧ ∃ k : ℕ, (3:ℝ)^k ≤ t ∧ t ≤ (13*3^k-3)/8 := by
  constructor
  · rintro (rfl|⟨k,hk,hl,hr⟩)
    · exact ⟨le_rfl,0,by norm_num⟩
    exact ⟨by linarith only [low hk,hl],k,hl,hr⟩
  rintro ⟨h,k,hl,hr⟩
  cases k with
  | zero =>
    left
    rw [pow_zero] at hr
    linarith only [h,hr]
  | succ k => exact Or.inr ⟨_,Nat.succ_pos _,hl,hr⟩

theorem section_formula : SectionFormula := by
  intro t ht
  have hp := div_pos one_pos ht
  have hc : 1/t ≤ 4/5 ↔ 5/4 ≤ t := by rw [div_le_iff₀ ht]; constructor <;> intro h <;> linarith
  refine ⟨(pairs_iff hp).trans hc,?_⟩
  rw [band_iff]
  by_cases h : 1/t ≤ 4/5
  · let F : Family := ⟨1/t,hp,h⟩
    rw [← F.set_eq,reaches,and_iff_right (hc.mp h)]
    exact exists_congr fun k => point ht k
  exact iff_of_false (fun h' => h (valid h')) (fun h' => h (hc.mpr h'.1))

theorem power (hk : 1 ≤ k) : (triple (1/((3:ℝ)^k))).Nonempty := by
  apply (section_formula _ (by positivity : 0 < (3:ℝ)^k)).2.mpr
  exact Or.inr ⟨k,hk,le_rfl,by linarith only [low hk]⟩

theorem separated : Separated := by
  intro k hk
  refine ⟨power hk,power (Nat.succ_pos k),?_⟩
  intro t hl hr
  have hh : 5/4 < t := by linarith only [hl,low hk]
  have hp := section_formula t (by linarith only [hh])
  refine ⟨hp.1.mpr hh.le,?_⟩
  rw [hp.2]
  rintro (he|⟨j,_,hj,hj'⟩)
  · exact hh.ne he.symm
  rcases le_or_gt j k with h|h
  · have ha := pow_le_pow_right₀ (show (1:ℝ) ≤ 3 by norm_num) h
    linarith only [hl,hj',ha]
  exact hr.not_ge ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) (show k+1 ≤ j from h)).trans hj)

end Sumsets.Spectra.Bands
