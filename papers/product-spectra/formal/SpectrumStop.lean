module

public import SpectrumPeak

/-! One stopping time works for all rows. It need not be a record for all of them. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Many

variable {D : Data} {i j d t v w : ℝ} {m n : ℤ}

namespace Orbit
open Data
variable (A : Orbit D d)

theorem earliest (hi : i ∈ D.I) (ha : 0 < D.a i) :
    ∃ n ≥ 0, A.marked i n ∧ D.a i*A.time n ≤ D.M i := by
  obtain ⟨n,hn,hm,hb⟩ := A.event hi ha 0
  rw [heightAt,at_zero,mul_one] at hb
  exact ⟨n,hn,hm,hb.trans (A.height hi _)⟩

theorem recover (hd : 0 ≤ d) (hw : Permit D d D.W)
    (hs : ∀ i ∈ D.I, 0 < D.a i → A.S n ≤ A.peak i) :
    ∃ t, Permit D d t ∧ A.S n ≤ 2-d*(1+t) := by
  by_cases h : A.S n ≤ 2-d*(1+D.W)
  · exact ⟨_,hw,h⟩
  have hp : 0 < d := by
    rcases hd.eq_or_lt with h₀|h₀
    · linarith only [(A.cost n).1.2,h,congrArg (· * (1+D.W)) h₀]
    exact h₀
  let t := (2-A.S n)/d-1
  have ht : A.S n + d*(1+t) = 2 := by
    unfold t
    field_simp
    ring
  have ht' : t ≤ D.W := le_of_mul_le_mul_left (a:=d)
    (by linarith only [h,ht]) hp
  refine ⟨t,⟨ht',?_⟩,by linarith only [ht]⟩
  intro i hi ha
  obtain ⟨m,_,hm,_⟩ := A.earliest hi ha
  let u := (2-A.peak i)/d-1
  have hu : A.peak i + d*(1+u) = 2 := by
    unfold u
    field_simp
    ring
  have hl : u ≤ t := le_of_mul_le_mul_left (a:=d) (by linarith only [ht,hu,hs i hi ha]) hp
  obtain ⟨hb,hv⟩ := A.peak_rate hi ha hm hp hu
  have he := sep hi ha hb
  refine ⟨?_,Duo.between he (by linarith only [he,ha,Data.one hi]) hl ht' hd hv
    (hw.2 i hi ha).2⟩
  linarith only [hb,mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr (small hi).le)]

/-- Minimise row peak costs, then stop at the next record of that row. -/
theorem stop (hd : 0 ≤ d) (hw : Permit D d D.W) :
    ∃ n ≥ 0, (∃ i ∈ D.I, 0 < D.a i ∧ D.a i*A.time n ≤ D.M i) ∧
      ∃ t, Permit D d t ∧ A.S n ≤ 2-d*(1+t) := by
  let J := {i ∈ D.I | 0 < D.a i}
  have hf : J.Finite := D.finite.sep _
  obtain ⟨i,hi,hmin⟩ := hf.toFinset.exists_min_image A.peak
    ⟨_,hf.mem_toFinset.mpr (show D.x ∈ J from ⟨D.mem,D.ap⟩)⟩
  have h := hf.mem_toFinset.mp hi
  obtain ⟨n,hn,hm,hb⟩ := A.earliest h.1 h.2
  refine ⟨n,hn,⟨i,h.1,h.2,hb⟩,A.recover hd hw ?_⟩
  exact fun j hj ha => (A.at_most hm).trans (hmin j (hf.mem_toFinset.mpr ⟨hj,ha⟩))

end Orbit
end Sumsets.Spectra.Many
