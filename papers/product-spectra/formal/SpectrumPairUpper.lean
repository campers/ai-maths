module

public import SpectrumPeakBound
public import SpectrumLinear

/-! The two upper bounds in (10), including a zero second value. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Duo

variable {W x y a b u v r t d g s : ℝ}

@[expose] def data (x a b z : ℝ) := if z = x then a else b

namespace Allowed
variable (h : Allowed W x y a b)
include h

theorem first : First W {x,y} (data x a b) x := by
  refine ⟨by simp,h.base,h.xw,by simpa [data] using h.ap,?_⟩
  intro v hv
  simp only [mem_insert_iff,mem_singleton_iff] at hv
  rcases hv with rfl|rfl
  · exact le_rfl
  exact h.xy.le

theorem pair_eq : two W x y a b = levels W {x,y} (data x a b) := by
  ext z
  simp [two,levels,data,h.xy.ne']

theorem upper_dim : dimH (two W x y a b) ≤ ENNReal.ofReal (answer W x y a b) := by
  rw [h.pair_eq]
  apply upper_from_records h.first
  intro T L S e ht he hf
  have hp : ∃ r ∈ ({x,y} : Set ℝ), 0 < data x a b r := ⟨x,h.first.1,h.first.2.2.2.1⟩
  obtain ⟨l,M,hr⟩ := ht.control hp
  obtain ⟨_,U,_,hs,hb⟩ := ht.2.2.2.2.2 y (by simp)
  have htest : Test W x y a b T L S U :=
    ⟨h,ht.2.1,⟨l,M,hr⟩,ht.2.2.2.2.1,hs,by simpa [data,h.xy.ne'] using hb,by simpa [data] using hf⟩
  have hh := local_lower W _ _ hp e ⟨T,L,S,ht,he⟩
  have hu := one_size h.base h.xw h.ap.le h.2.2.2.2.1
  have hsub : levels W {x,y} (data x a b) ∩ Ioo (0:ℝ) 1 ⊆ one W x a := by
    rw [← h.pair_eq]
    exact fun _ hz => ⟨hz.1.1,hz.1.2.1⟩
  have hv := ((hh.2 0 1 zero_lt_one).2.trans (dimH_mono hsub)).trans_eq hu.2.1
  exact ENNReal.ofReal_le_ofReal (htest.max_rate he hh.1
    (by_contra fun hn => ((ENNReal.ofReal_lt_ofReal_iff hh.1).mpr (lt_of_not_ge hn)).not_ge hv))

end Allowed
end Sumsets.Spectra.Duo
