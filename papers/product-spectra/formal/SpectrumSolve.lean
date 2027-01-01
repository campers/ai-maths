module

public import SpectrumSteps

/-! The two accumulators represent exactly the prefix and history at the same index. -/

public section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Duo

variable {W x y a b : ℚ}

theorem scan_visit (hb : 0 < b) (n j : ℕ)
    (hn : a*ratHistory W x y a b (j+n) ≤ b) :
    ∃ i, ready W x y a b i ∧ scan W x y a b n (ratHistory W x y a b j)
      (ratPrefix W x y a b j) = ratVisit W x y a b i := by
  induction n generalizing j with
  | zero =>
    exact ⟨j,Or.inr hn,by rw [scan,ratVisit,ite_eq_right hb.ne']⟩
  | succ n ih =>
    rw [scan]
    split
    · next h => exact ⟨j,Or.inr h,by rw [ratVisit,ite_eq_right hb.ne']⟩
    rw [show j+(n+1) = j+1+n by omega] at hn
    obtain ⟨i,hi,h⟩ := ih (j+1) hn
    exact ⟨i,hi,by simpa only [ratPrefix,ratHistory] using h⟩

theorem solution (h : valid W x y a b) :
    ∃ i, ready W x y a b i ∧ solve W x y a b = some (ratAnswer W x y a b i) := by
  rw [solve,ite_eq_left h]
  obtain ⟨hx,hy,hw,hp,hc,hb,hd,he⟩ := h
  rcases eq_or_lt_of_le hp with hz|ha
  · exact ⟨0,Or.inr (by rw [← hz,zero_mul];exact hb),by rw [ratAnswer,← hz,ite_eq_left rfl,ite_eq_left rfl]⟩
  rw [ite_eq_right ha.ne']
  rcases eq_or_lt_of_le hb with hz|hb
  · refine ⟨0,Or.inl hz.symm,?_⟩
    simp only [ratAnswer,ratVisit,ite_eq_right ha.ne',ite_eq_left hz.symm]
  have hA : Allowed W x y a b := by
    unfold Allowed
    exact_mod_cast (show 1 ≤ x ∧ x < y ∧ y < W ∧ 0 < a ∧ a ≤ (W-x)/W ∧ 0 ≤ b ∧
      (1-b)/y ≤ (1-a)/x ∧ b/(W-y) ≤ a/(W-x) from ⟨hx,hy,hw,ha,hc,hb.le,hd,he⟩)
  obtain ⟨i,hi,hs⟩ := scan_visit hb (steps y a b) 0
    (by rw [zero_add];exact enough hA hb)
  refine ⟨i,hi,?_⟩
  simp only [ratHistory,ratPrefix] at hs
  simp only [ratAnswer,ite_eq_right ha.ne',ite_eq_right hb.ne',hs]

theorem decision : Decision := by
  intro W x y a b
  rw [← feasible_iff]
  by_cases h : valid W x y a b
  · obtain ⟨i,hi,he⟩ := solution h
    obtain ⟨hx,hy,hw,hp⟩ := feasible_iff.mp h
    rw [he]
    refine ⟨by simp [h],fun d hd => ?_⟩
    rw [← Option.some.inj hd]
    exact (evaluation W x y a b hx hy hw hp).2 i hi
  simp [solve,h]

end Sumsets.Spectra.Duo
