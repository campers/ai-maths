module

public import SpectrumPlaneColumns

/-! Neither polynomial in the parameter vanishes identically at any fixed complex argument. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Distribution
open Polynomial

variable {z g j r : ℂ}

theorem ColumnAt.nonzero_seven (H : ColumnAt z g j) (h : coeff₀ z g j = 0) : z ≠ 7 := by
  intro hz
  obtain ⟨hg,hj⟩ := H.seven hz
  rw [coeff₀,hz,hj] at h
  have he : (-56:ℂ)*g^2=0 := by linear_combination h
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ hg) he

theorem ColumnAt.line (H : ColumnAt z g j) (h : coeff₀ z g j = 0) :
    144*j*(j-g) ≠ 0 := by
  have hn := H.nonzero_seven h
  intro e
  rcases mul_eq_zero.mp e with e|e
  · have hj := (mul_eq_zero.mp e).resolve_left (by norm_num)
    rw [coeff₀,hj,mul_zero,sub_zero] at h
    have hz := (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ (H.separate hj))
    exact H.fifteen (sub_eq_zero.mp hz).symm hj
  have hj := sub_eq_zero.mp e
  have hg : g ≠ 0 := by intro h₀; exact H.separate (hj.trans h₀) h₀
  rw [coeff₀,hj] at h
  have he : 3*(7-z)*g^2=0 := by linear_combination h
  exact mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr (Ne.symm hn)))
    (pow_ne_zero _ hg) he

theorem ColumnAt.conic (H : ColumnAt z g j) (hr : r ≠ 0) (h : coeff₀ z g j = 0)
    (h₁ : coeff₁ z g j r = 0) (h₂ : coeff₂ z j r = 0) : False := by
  have hf : (15-z)*r-4*11*j = 0 := (mul_eq_zero.mp h₂).resolve_left hr
  have ha : 15-z ≠ 0 := by
    intro e
    apply H.fifteen (sub_eq_zero.mp e).symm
    linear_combination (-1/44)*hf+(r/44)*e
  have hj : j ≠ 0 := by
    intro e
    rw [e,mul_zero,sub_zero] at hf
    exact mul_ne_zero ha hr hf
  have hs : r*((15-z)*g+3*(7-z)*j) = 0 := by
    unfold coeff₁ at h₁
    linear_combination h₁+(j-g)*hf
  have hb := (mul_eq_zero.mp hs).resolve_left hr
  have hd : g*((15-z)*g-2*(z-3)*j) = 0 := by unfold coeff₀ at h; linear_combination h
  rcases mul_eq_zero.mp hd with e|e
  · rw [e,mul_zero,zero_add] at hb
    exact mul_ne_zero (mul_ne_zero (by norm_num)
      (sub_ne_zero.mpr (Ne.symm (H.nonzero_seven h)))) hj hb
  apply mul_ne_zero ha hj
  linear_combination hb-e

end Sumsets.Spectra.IntegerFamily.Distribution
