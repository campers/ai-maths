module

public import SpectrumFormSize
public import SpectrumSpecialize

/-! An absolute height bound and the exact total degree cap used by the analytic hypothesis. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Distribution
open MvPolynomial


theorem maxCoeff_pos {p : Plane} (h : 0 < deg p) : 1 ≤ maxCoeff p := by
  have hn : p ≠ 0 := by
    intro e
    simp [e,deg,asPoly] at h
  obtain ⟨i,hi⟩ : ∃ i, p.coeff i ≠ 0 := by
    by_contra! hc
    apply hn
    ext i
    simpa using hc i
  exact (show 1 ≤ (p.coeff i).natAbs from Int.natAbs_pos.mpr hi).trans
    (Finset.le_sup (f:=fun j => (p.coeff j).natAbs) (mem_support_iff.mpr hi))

theorem size_all (i : Bool) {m : ℕ} (hm : 1 ≤ m) :
    Bound (family i m) (2*m+2) (2^18*(bound m)^2) := by
  have hz := Bound.var 0
  have ht := Bound.var 1
  have h (n : ℕ) (hn : n ≤ 1276) : Bound n 0 (bound 0) :=
    (Bound.nat n).mono le_rfl (hn.trans (by decide))
  cases i
  · have u := h 587 (by decide)
    have v := h 1276 le_rfl
    simp only [Nat.cast_ofNat] at u v
    obtain ⟨hg,hj⟩ := size_grow u v hz m
    exact size_full hm hz ht hg hj
  have u := h 1 (by decide)
  have v := h 8 (by decide)
  simp only [Nat.cast_one,Nat.cast_ofNat] at u v
  obtain ⟨hg,hj⟩ := size_grow u v hz m
  exact size_side hm hz ht hg hj (size_offset _)

theorem input_size : InputSize := by
  intro i m hm
  have h := size_all i hm
  exact ⟨h.degree,maxCoeff_pos (deg_pos hm i),h.coefficient.trans (bound_limit _)⟩

end Sumsets.Spectra.IntegerFamily.Distribution
