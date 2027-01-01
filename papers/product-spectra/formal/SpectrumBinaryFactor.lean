module

public import SpectrumBinaryElement

/-! One large irreducible factor suffices as soon as the selected real root has degree greater than two. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Binary
open Polynomial IntermediateField

variable {x y z t u v : A} {r s : ℝ} {k n m : ℕ}


theorem degree_from_norm (hx : IsIntegral ℚ z) (ht : t ∈ ℚ⟮z⟯)
    (h : ‖t‖^n = 1/2) : n ≤ (minpoly ℚ z).natDegree := by
  let := IntermediateField.adjoin.finiteDimensional hx
  let v (i : Fin n) : ℚ⟮z⟯ := (⟨t,ht⟩ : ℚ⟮z⟯)^i.val
  have hv : LinearIndependent ℚ v := by
    apply LinearIndependent.of_comp (ℚ⟮z⟯).val.toLinearMap
    have he : (ℚ⟮z⟯).val.toLinearMap ∘ v = fun i : Fin n => t^i.val := by
      ext i
      simp [v]
    rw [he]
    exact independent h
  simpa only [Fintype.card_fin,IntermediateField.adjoin.finrank hx]
    using hv.fintype_card_le_finrank

theorem Good.large_factor {c : ℚ} (g : Good c) (k : ℕ) :
    ∃ f : ℚ[X], Irreducible f ∧ f ∣ P c (2*2^k) ∧ 2*(2*2^k-1) ≤ f.natDegree := by
  obtain ⟨z,h,he⟩ := g.root k
  have hp : P c (2*2^k) ≠ 0 := by
    intro e
    have hh := g.origin (2^k)
    rw [e,map_zero,norm_zero] at hh
    exact (show 0 < ((1/2:ℝ)^(2^k))^2 by positivity).ne hh
  have hi : IsIntegral ℚ z := IsAlgebraic.isIntegral (K:=ℚ) ⟨_,hp,he⟩
  exact ⟨_,minpoly.irreducible hi,minpoly.dvd ℚ z he,degree_from_norm hi
    (div_mem (mem_adjoin_simple_self ℚ z) (discr_mem c z _)) (h.quotient g he)⟩

/-- The degree of a root which cannot belong to the complementary factor. -/
theorem transfer_large {p f : ℚ[X]} {u : ℝ}
    (hn : p ≠ 0) (hi : Irreducible f) (hd : f ∣ p)
    (hl : p.natDegree ≤ f.natDegree + 2)
    (he : aeval u p = 0) (hu : 2 < (minpoly ℚ u).natDegree) :
    (minpoly ℚ u).natDegree = f.natDegree := by
  obtain ⟨q,hq⟩ := hd
  subst p
  have hq : q ≠ 0 := right_ne_zero_of_mul hn
  rw [natDegree_mul hi.ne_zero hq] at hl
  rw [map_mul] at he
  have hf := (mul_eq_zero.mp he).resolve_right fun hs =>
    hu.not_ge ((natDegree_le_of_dvd (minpoly.dvd ℚ _ hs) hq).trans (by omega))
  rw [← minpoly.eq_of_irreducible hi hf,
    natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hi.ne_zero))]

end Sumsets.Spectra.IntegerFamily.Binary
