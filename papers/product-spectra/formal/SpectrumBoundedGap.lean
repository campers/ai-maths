module

public import SpectrumRealPlace

/-! Uniform height of the selected root for m ≥ 82 implies separation from the rational limit. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {N m : ℕ} {a b r c : ℚ} {s x y z : ℝ}


open Height

@[local simp] theorem val_num (L : IntermediateField ℚ ℝ) (n : ℕ) [n.AtLeastTwo] :
    ((ofNat(n):L):ℝ) = ofNat(n) := map_ofNat L.val n

/-- Lift the real trajectory into the field, including the choice of nonzero coefficient. -/
theorem Root.bound_in (H : Root N m a b r c s) (hm : 82 ≤ m)
    (h : Eigen a b s (variableZ (dim N)) x y)
    (L : IntermediateField ℚ ℝ) [NumberField L]
    (hz : variableZ (dim N) ∈ L) (hs : s ∈ L) (hx : x ∈ L) (hy : y ∈ L) :
    -Real.log (65455/308473-dim N) ≤ 11000*wt L := by
  let Z : L := ⟨_,hz⟩
  let S : L := ⟨_,hs⟩
  let X : L := ⟨_,hx⟩
  let Y : L := ⟨_,hy⟩
  have hb : logHeight₁ Z ≤ 5417*wt L := by
    refine H.selected_height (x:=X) (y:=Y) (s:=S) hm ?_ ?_ ?_ ?_ ?_ ?_
    · intro he
      have he' := congrArg (fun u : L => (u:ℝ)) he
      simp [Z] at he'
      linarith only [he',(var_bounds H.rate).2]
    · exact Subtype.ext (by simpa [Z,S] using H.last)
    · apply Subtype.ext
      simp [X,Y]
      linarith only [h.1,h.2.1]
    · exact Subtype.ext h.1
    · intro he
      apply h.2.2
      simpa [Z,S,Y,coef,initial,following] using congrArg (fun u : L => (u:ℝ)) he
    · apply Subtype.ext
      simpa [Z,S,X,Y,coef,initial,following] using H.relation h
  have hg := gap_height hb
  have ht := (real_place L _).trans hg
  simpa [Z,undo H.rate] using ht

theorem Root.separation (H : Root N m a b r c s) (hm : 82 ≤ m) :
    -Real.log (65455/308473-dim N) ≤ 22000*exponent N := by
  obtain ⟨x,y,h⟩ := H.choose_eigen
  obtain ⟨L,hz,hs,hx,hy,hf,hd⟩ := H.small_field h
  let _ : NumberField L := ⟨⟩
  have hb := H.bound_in hm h L hz hs hx hy
  rw [wt,NumberField.totalWeight_eq_finrank] at hb
  have hv : (Module.finrank ℚ L : ℝ) ≤ 2*(exponent N:ℝ) := by exact_mod_cast hd
  linarith only [hb,hv]

end Sumsets.Spectra.IntegerFamily
