module

public import SpectrumPrimeClear

/-! Choose a full-degree member inside an interval and a second direction of strictly smaller degree. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Pencil
open Polynomial


variable {U V : ℚ[X]} {N : ℕ}

theorem leading_pair (hu : U ≠ 0) (hv : V ≠ 0) :
    U.coeff (max U.natDegree V.natDegree) ≠ 0 ∨ V.coeff (max U.natDegree V.natDegree) ≠ 0 := by
  rcases le_total V.natDegree U.natDegree with h|h
  · exact Or.inl (by rw [max_eq_left h,coeff_natDegree];exact leadingCoeff_ne_zero.mpr hu)
  exact Or.inr (by rw [max_eq_right h,coeff_natDegree];exact leadingCoeff_ne_zero.mpr hv)

theorem choose_base (hv : V ≠ 0)
    {l u : ℝ} (hl : l < u) :
    ∃ t : ℚ, (t:ℝ) ∈ Ioo l u ∧ (U-C t*V).natDegree = max U.natDegree V.natDegree := by
  let n := max U.natDegree V.natDegree
  have h₀ : U.coeff n ≠ 0 ∨ V.coeff n ≠ 0 := by
    by_cases he : U = 0
    · unfold n
      rw [he,natDegree_zero,max_eq_right (Nat.zero_le _),coeff_natDegree]
      exact Or.inr (leadingCoeff_ne_zero.mpr hv)
    exact leading_pair he hv
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn hl
  obtain ⟨s,hs,hs'⟩ := exists_rat_btwn hr'
  have ht : ∃ t : ℚ, (t:ℝ) ∈ Ioo l u ∧ U.coeff n ≠ t*V.coeff n := by
    by_cases hh : U.coeff n = r*V.coeff n
    · refine ⟨s,⟨hr.trans hs,hs'⟩,?_⟩
      have hn : V.coeff n ≠ 0 := by
        intro he
        exact h₀.elim (fun h => h (by rw [hh,he,mul_zero])) (fun h => h he)
      intro e
      exact hs.ne (congrArg (fun q : ℚ => (q:ℝ)) (mul_right_cancel₀ hn (hh.symm.trans e)))
    exact ⟨r,⟨hr,hr'⟩,hh⟩
  obtain ⟨t,ht,he⟩ := ht
  refine ⟨t,ht,le_antisymm ((natDegree_sub_le _ _).trans
    (max_le_max le_rfl (natDegree_C_mul_le _ _))) ?_⟩
  by_contra! hh
  have hh' := coeff_eq_zero_of_natDegree_lt hh
  rw [coeff_sub,coeff_C_mul,sub_eq_zero] at hh'
  exact he hh'

theorem cancel_top (h : V.natDegree ≤ U.natDegree) (hu : 0 < U.natDegree) :
    ∃ b : ℚ, (V-C b*U).natDegree < U.natDegree := by
  let b := V.coeff U.natDegree / U.leadingCoeff
  have hh : (V-C b*U).natDegree ≤ U.natDegree :=
    (natDegree_sub_le _ _).trans (max_le h (natDegree_C_mul_le _ _))
  refine ⟨b,hh.lt_of_ne ?_⟩
  intro he
  have h' := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (hu.trans_eq he.symm))
  rw [← coeff_natDegree,he,coeff_sub,coeff_C_mul,coeff_natDegree] at h'
  exact h' (sub_eq_zero.mpr
    (div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hu))).symm)

end Sumsets.Spectra.Pencil
