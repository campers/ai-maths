module

public import SpectrumHeightsQuestion
public import SpectrumEigenPowers

/-! An arbitrary root of (25) gives a scalar relation, including the case of zero denominator. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.AllRoots
open Polynomial Height

variable {K : Type*} [Field K] [CharZero K] [AdmissibleAbsValues K]
variable {N m : ℕ} {a b r c : ℚ} {s x y z : K}

theorem log_upper (h : rangeOf N m) : Real.log N ≤ 22*m := by
  have hp : 0 < (N:ℝ) := by have := h.1; exact_mod_cast (show 0 < N by omega)
  have hu := Real.log_le_log hp h.2.2
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at hu
  have h₁ := log_base_two (m:=19) (by norm_num : (0:ℝ) < 500000) (by norm_num)
  have h₂ := mul_le_mul_of_nonneg_left
    (log_base_two (m:=3) (by norm_num : (0:ℝ) < 414/95) (by norm_num)) (Nat.cast_nonneg m)
  have hm : (1:ℝ) ≤ m := by exact_mod_cast h.2.1
  norm_num at h₁ h₂
  linarith only [hm,hu,h₁,h₂]

theorem rangeOf.cap (h : rangeOf N m) (hc : c = 36/((N:ℚ)-6)) :
    c ∈ Ioc (0:ℚ) (1/1856) := by
  have hh : 66822 ≤ (N:ℚ) := by exact_mod_cast h.1
  have hu : 0 < (N:ℚ)-6 := by linarith only [hh]
  rw [hc,mem_Ioc]
  exact ⟨by positivity,(div_le_iff₀ hu).mpr (by linarith only [hh])⟩

/-- At J = 0 a root other than fifteen also has E = 0. We may then
use s = 0 with zero constant in the auxiliary quadratic. -/
theorem terminal (hn : 15-z ≠ 0) (he : aeval z (equation a b r c m) = 0) :
    ∃ s c' : K, form a b z s m = 2*r ∧
    (15-z)*s^2-4*(z-3+2*c')*s+16*c' = 0 ∧ logHeight₁ c' ≤ logHeight₁ (c:K) := by
  let E := aeval z (G a b m)+(r:K)
  let J' := aeval z (J a b m)
  have hv : (15-z)*E*E-2*(z+(-3+2*c))*E*J'+4*c*J'*J' = 0 := by
    simpa [E,J',equation] using he
  by_cases ht : J' = 0
  · rw [ht] at hv
    simp only [mul_zero,sub_zero,add_zero] at hv
    have hz : E = 0 := by
      by_contra h
      exact mul_ne_zero (mul_ne_zero hn h) h hv
    refine ⟨0,0,?_,by ring,logHeight₁_zero.trans_le (zero_le_logHeight₁ _)⟩
    dsimp only [E] at hz
    unfold form
    linear_combination -2*hz
  refine ⟨2*E/J',c,?_,?_,le_rfl⟩
  · change J'*(2*E/J')-2*aeval z (G a b m) = _
    rw [mul_div_cancel₀ _ ht]
    unfold E
    ring
  field_simp
  linear_combination 4*hv

end Sumsets.Spectra.IntegerFamily.AllRoots
