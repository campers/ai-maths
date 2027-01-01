module

public import SpectrumPrimeGauss

/-! The second factor is uniformly bounded as the prime varies. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Pencil
open Polynomial


theorem coeff_ceiling (A : ℤ[X]) : ∃ c : ℝ, ∀ i, |(A.coeff i:ℝ)| ≤ c := by
  obtain ⟨c,h⟩ := (A.coeff.finite_range.image (fun z : ℤ => |(z:ℝ)|)).bddAbove
  exact ⟨c, fun i => h ⟨_, ⟨i,rfl⟩,rfl⟩⟩

theorem pencil_bound (U V : ℤ[X]) :
    ∃ C : ℝ, ∀ p : ℕ, p.Prime → ∀ i, |((atPrime U V p).coeff i:ℝ)| ≤ C*p := by
  obtain ⟨x,hx⟩ := coeff_ceiling U
  obtain ⟨y,hy⟩ := coeff_ceiling V
  refine ⟨x+y,fun p hp i => ?_⟩
  have hl : (1:ℝ) ≤ p := by exact_mod_cast hp.one_le
  have he : 0 ≤ (p:ℝ) := by positivity
  simp only [atPrime,coeff_add,coeff_C_mul,Int.cast_add,Int.cast_mul,Int.cast_natCast]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg he]
  linarith only [mul_le_mul_of_nonneg_left (hx i) he,
    (hy i).trans (le_mul_of_one_le_right ((abs_nonneg _).trans (hy i)) hl)]

/-- All exceptional specialisations have a nonconstant integer factor in one finite set. -/
theorem small_factor {U V : ℤ[X]} (h : V.natDegree < U.natDegree) :
    ∃ S : Set ℤ[X], S.Finite ∧ ∀ p : ℕ, p.Prime →
      ¬ Irreducible ((atPrime U V p).map (algebraMap ℤ ℚ)) →
      ∃ A ∈ S, 0 < A.natDegree ∧ A ∣ atPrime U V p := by
  obtain ⟨C,hc⟩ := pencil_bound U V
  obtain ⟨e,he,hh⟩ := product_bound U.natDegree
  refine ⟨_,box_finite U.natDegree (C/e),?_⟩
  intro p hp hr
  obtain ⟨a,b,ha,ha',hb',hd⟩ := large_factor h hp hr
  have ha₀ := ne_zero_of_natDegree_gt ha'
  have hb₀ := ne_zero_of_natDegree_gt hb'
  have hn := (degree_atPrime h hp).1
  rw [ha,natDegree_mul ha₀ hb₀] at hn
  have hu : a.natDegree ≤ U.natDegree := by omega
  obtain ⟨x,hx,hx',h₁⟩ := scale ha₀ hu
  obtain ⟨y,hy,hy',h₂⟩ := scale hb₀ (show b.natDegree ≤ U.natDegree by omega)
  have hp' : (p:ℝ) ≤ y :=
    (prime_le hd (leadingCoeff_ne_zero.mpr hb₀)).trans (hy' b.natDegree)
  obtain ⟨k,hk⟩ := hh _ _ h₁ h₂
  rw [product_scale,← ha,abs_div,abs_of_pos (mul_pos hx hy),le_div_iff₀ (mul_pos hx hy)] at hk
  have ht : x ≤ C/e := by
    apply (le_div_iff₀ he).mpr
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < p by exact_mod_cast hp.pos)
    linarith only [hk.trans (hc p hp k),mul_le_mul_of_nonneg_left hp' (mul_pos he hx).le]
  exact ⟨a,⟨hu,fun i => (hx' i).trans ht⟩,ha',b,ha⟩

end Sumsets.Spectra.Pencil
