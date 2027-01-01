module

public import SpectrumSelectIndex
public import SpectrumException

/-! Nonemptiness, exact dimension and the unique selected rate throughout the real range of Theorem 2. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {d e θ φ c b N : ℝ} {n j : ℕ}


theorem fibre_eq (h : 66822 ≤ N) : fibre N = second.E (cOf N) :=
  family_link.2 N (by linarith only [h])

theorem of_selected (h : 66822 ≤ N) (hd : Selected N d) : dim N = d := by
  obtain ⟨n,θ,ht⟩ := hd
  rw [dim,fibre_eq h,ht.size.2,ENNReal.toReal_ofReal ht.dp.le]

theorem selected (h : 66822 ≤ N) : Selected N (dim N) := by
  obtain ⟨d,hd⟩ := selection h
  rw [of_selected h hd]
  exact hd

theorem all_real : AllReal := by
  intro N h
  obtain ⟨n,θ,hs⟩ := selected h
  refine ⟨?_,⟨hs.lo,hs.hi⟩,fun d => ⟨fun hd => (of_selected h hd).symm,
    fun e => e.symm ▸ selected h⟩,?_⟩
  · rw [fibre_eq h]; exact hs.size.1
  intro l r hl
  rw [fibre_eq h]
  exact hs.local_size hl

end Sumsets.Spectra.IntegerFamily
