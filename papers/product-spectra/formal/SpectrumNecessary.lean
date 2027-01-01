module

public import SpectrumRetain

/-! Necessity of the two finite tests, including equality at the Hausdorff dimension. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Many

variable {D : Data} {i j d t v w : ℝ}

theorem Orbit.trip (A : Orbit D d) (hd : 0 ≤ d) (hw : Permit D d D.W)
    (hj : j ∈ D.I) (ha : 0 < D.a j) (hh : A.U j 0 = D.a j) : Trip D d j := by
  obtain ⟨k,he,hc⟩ := A.truncate hj ha
  have hs := A.start_cover hj he
  obtain ⟨B,hb,hb'⟩ := A.portion hj hs hc k
  rw [neg_add_cancel] at hb'
  obtain ⟨n,hn,⟨i,hi,hp,hq⟩,t,ht,hl⟩ := A.stop hd hw
  have hc' := hc.trans (A.ordered (show -(k:ℤ) ≤ 0 by omega))
  obtain ⟨Q,hu,hu'⟩ := A.portion hj hb' hc' n.toNat
  rw [zero_add,Int.toNat_of_nonneg hn] at hu'
  refine ⟨_,_,B,Q,k,n.toNat,A.reset_pos _,A.reset_bound _,?_,hb,hb'.1.trans A.at_zero,
    A.floor_of hb',?_,hu,A.floor_of hu',⟨i,hi,hp,by rw [hu'.1];exact hq⟩,t,ht,?_⟩
  · have h := (A.reset_end _).trans he
    rwa [sub_add_cancel] at h
  · have he₁ := hb'.2.2.1 j hj
    have he₂ := hb'.2.2.2
    rw [Orbit.heightAt,A.at_zero,hh,mul_one] at he₁ he₂
    exact le_antisymm (by simpa using he₂) he₁
  rw [hu'.1]
  exact hu'.2.1.trans (mul_le_mul_of_nonneg_right hl (A.positive _).le)

theorem necessary (h : D.AtLeast d) (hd : 0 ≤ d) : Test D d := by
  refine ⟨endpoints h,fun j hj ha => ?_⟩
  obtain ⟨A,hh⟩ := visit_limits D d h j hj
  exact A.trip hd (endpoint h) hj ha hh

end Sumsets.Spectra.Many
