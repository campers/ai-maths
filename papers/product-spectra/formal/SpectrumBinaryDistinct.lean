module

public import SpectrumBinaryRoot

/-! A single element of norm 2 to the power −1/n gives n independent powers. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Binary
open Polynomial

variable {x y z t u v : A} {r s : ℝ} {k n m : ℕ}


theorem weighted {q : ℚ} (hq : q ≠ 0) (h : ‖x‖^n = 1/2) (i : ℕ) :
    ∃ k : ℤ, ‖(q:A)*x^i‖^n = (2:ℝ)^(k*n-i) := by
  obtain ⟨k,hk⟩ := rational_scale hq
  refine ⟨k,?_⟩
  rw [norm_mul,mul_pow,norm_pow,hk,← pow_mul,mul_comm i n,pow_mul,h,
    zpow_sub₀ (by norm_num),zpow_mul,zpow_natCast,zpow_natCast,one_div,inv_pow,div_eq_mul_inv]

theorem distinct {a b : ℚ} {i j : Fin n} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ‖x‖^n = 1/2) (he : ‖(a:A)*x^i.val‖ = ‖(b:A)*x^j.val‖) : i=j := by
  obtain ⟨k,hk⟩ := weighted ha h i.val
  obtain ⟨l,hl⟩ := weighted hb h j.val
  rw [he,hl,zpow_right_inj₀ (by norm_num : (0:ℝ) < 2) (by norm_num)] at hk
  have hi : (i.val:ℤ) < n := by exact_mod_cast i.isLt
  have hj : (j.val:ℤ) < n := by exact_mod_cast j.isLt
  have hlk : l=k := by
    rcases lt_trichotomy l k with h₁|h₁|h₁
    · have hh := mul_le_mul_of_nonneg_right (show l+1 ≤ k by omega) (Int.natCast_nonneg n)
      linarith only [hh,hi,hk,Int.natCast_nonneg j.val]
    · exact h₁
    have hh := mul_le_mul_of_nonneg_right (show k+1 ≤ l by omega) (Int.natCast_nonneg n)
    linarith only [hh,hj,hk,Int.natCast_nonneg i.val]
  subst l
  exact Fin.ext (by omega)

theorem independent (h : ‖x‖^n = 1/2) :
    LinearIndependent ℚ (fun i : Fin n => x^i.val) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  by_contra hj
  have hx : x ≠ 0 := by
    rintro rfl
    have hn : n ≠ 0 := by have := j.isLt; omega
    simp [hn] at h
  let f (i : Fin n) : A := (g i:A)*x^i.val
  have hpos : 0 < ‖f j‖ := norm_pos_iff.mpr
    (mul_ne_zero (by exact_mod_cast hj) (pow_ne_zero _ hx))
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image Finset.univ
    (fun a => ‖f a‖) ⟨j,Finset.mem_univ _⟩
  have hp := hpos.trans_le (hmax j (Finset.mem_univ _))
  have hn : g i ≠ 0 := by intro he; simp [f,he] at hp
  have hm : ∀ a ∈ Finset.univ, a ≠ i → ‖f a‖ < ‖f i‖ := by
    intro a ha he
    by_cases h₀ : g a = 0
    · simpa [f,h₀] using hp
    exact (hmax a ha).lt_of_ne fun hd => he (distinct h₀ hn h hd)
  have he := ultra.apply_sum_eq_of_lt f norm_neg hi hm
  have hz : ∑ i, f i = 0 := by simpa [f,Algebra.smul_def] using hg
  rw [hz,norm_zero] at he
  exact hp.ne he

end Sumsets.Spectra.IntegerFamily.Binary
