module

public import RationalCalculation
public import RationalProof
public import SpectrumSolve

/-! Agreement with the separate two-value calculator at every rational trial. -/

@[expose] public section
namespace Sumsets.Spectra.Decide

open MeasureTheory

theorem pair_agreement : PairAgreement := by
  intro W x y a d hx hy hw hd
  have hc : 1 < W := hx.trans_lt (hy.trans hw)
  have hi : ∀ i ∈ [x,y], 1 ≤ i ∧ i < W := by
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
    exact ⟨⟨hx,hy.trans hw⟩,(hx.trans hy.le),hw⟩
  have he : slice W [x,y] a = two W x y (a x) (a y) := by
    ext z
    simp [slice,two]
  have hh := Duo.decision W x y (a x) (a y)
  rw [(decision W [x,y] a d hc hi hd).1,he]
  cases h : Duo.solve W x y (a x) (a y) with
  | none =>
    constructor
    · rintro ⟨hne,_⟩
      exact False.elim ((hh.1.mp h) ⟨hx,hy,hw,hne⟩)
    rintro ⟨_,h',_⟩
    contradiction
  | some q =>
    obtain ⟨hq,hsize⟩ := hh.2 q h
    have hne : (two W x y (a x) (a y)).Nonempty := by
      by_contra hempty
      have hbad := hh.1.mpr (fun hs => hempty hs.2.2.2)
      rw [h] at hbad
      contradiction
    have hp : (0:ℝ) ≤ q := by exact_mod_cast hq.le
    rw [hsize,ENNReal.ofReal_le_ofReal_iff hp,Rat.cast_le]
    simp [hne]

end Sumsets.Spectra.Decide
