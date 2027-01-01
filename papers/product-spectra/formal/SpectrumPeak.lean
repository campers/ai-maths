module

public import SpectrumMarker
public import SpectrumEndpoints

/-! A single-row peak estimate with no slack in the dimension. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Many

variable {D : Data} {i j d t v w : ℝ} {m n : ℤ}

namespace Orbit
open Data
variable (A : Orbit D d)

def peak (i : ℝ) := sSup (A.S '' {n | A.marked i n})

theorem at_most (h : A.marked i n) : A.S n ≤ A.peak i := by
  unfold peak
  refine le_csSup ?_ ⟨n,h,rfl⟩
  exact ⟨1,by rintro _ ⟨m,_,rfl⟩; exact (A.cost m).1.2⟩

theorem peak_le (ht : A.marked i n) {s : ℝ} (h : ∀ k, A.marked i k → A.S k ≤ s) :
    A.peak i ≤ s := csSup_le ⟨_,n,ht,rfl⟩ (by rintro _ ⟨k,hk,rfl⟩;exact h k hk)

theorem peak_rec (hi : i ∈ D.I) (ha : 0 < D.a i) (h : A.marked i n) :
    D.a i*(A.S n+i-1) ≤ (A.peak i-D.a i)*(A.T n-i) := by
  obtain ⟨m,hm,h₁⟩ := A.later hi ha h
  have hp := Data.sep hi ha (A.mark_bound hi h)
  linarith only [h₁,mul_le_mul_of_nonneg_right (A.at_most hm)
    (show 0 ≤ A.T n-i by linarith only [hp,ha])]

theorem peak_pos (hi : i ∈ D.I) (ha : 0 < D.a i) (h : A.marked i n) :
    D.a i < A.peak i := by
  have hv := Data.sep hi ha (A.mark_bound hi h)
  have hp : 0 < A.S n+i-1 := by linarith only [A.basal n,D.bp,Data.one hi]
  exact sub_pos.mp (pos_of_mul_pos_left ((mul_pos ha hp).trans_le (A.peak_rec hi ha h))
    (show 0 ≤ A.T n-i by linarith only [ha,hv]))

/-- The cost ceiling for one row. The proof takes a supremum before selecting the return ratio. -/
theorem peak_rate (hi : i ∈ D.I) (ha : 0 < D.a i) (h : A.marked i n)
    (hd : 0 < d) {u : ℝ} (hu : A.peak i+d*(1+u) = 2) :
    D.a i*u ≤ u-i ∧ d ≤ value i (D.a i) u := by
  let g := A.peak i
  have hg : 0 < g-D.a i := sub_pos.mpr (A.peak_pos hi ha h)
  have he := A.peak_le h (s:=2-d*(1+i/(1-D.a i))) (by
    intro k hk
    have h₁ : i/(1-D.a i) ≤ A.T k :=
      (div_le_iff₀ (sub_pos.mpr (small hi))).mpr (by linarith only [A.mark_bound hi hk])
    linarith only [A.budget k,mul_le_mul_of_nonneg_left h₁ hd.le])
  have hv := le_of_mul_le_mul_left (a:=d)
    (show d*(i/(1-D.a i)) ≤ d*u by linarith only [he,hu]) hd
  rw [div_le_iff₀ (sub_pos.mpr (small hi))] at hv
  have hb : D.a i*u ≤ u-i := by linarith only [hv]
  have hc : 0 < d*D.a i+(g-D.a i) := add_pos (mul_pos hd ha) hg
  have hf : g ≤ ((g-D.a i)*(2-d*(1+i))-d*D.a i*(i-1))/(d*D.a i+(g-D.a i)) := by
    apply A.peak_le h
    intro k hk
    rw [le_div_iff₀ hc]
    have hh : D.a i*(A.S k+i-1) ≤ (g-D.a i)*(A.T k-i) := A.peak_rec hi ha hk
    linarith only [mul_le_mul_of_nonneg_left hh hd.le,
      mul_le_mul_of_nonneg_left (A.budget k) hg.le]
  rw [le_div_iff₀ hc] at hf
  have hsep := Data.sep hi ha hb
  refine ⟨hb, (Duo.criterion hsep (by linarith only [hsep,Data.one hi,ha])).mpr ?_⟩
  apply nonneg_of_mul_nonneg_left _ hd
  change g + d*(1+u) = 2 at hu
  linarith only [hf,congrArg (· * (g-D.a i)) hu,congrArg (· * (d*(u-i-D.a i))) hu]

end Orbit
end Sumsets.Spectra.Many
