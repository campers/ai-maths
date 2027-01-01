module

public import SpectrumFirstWindow

/-! Exact certificates for the first two entries tested by product_degrees.py. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Degrees
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Polynomial


theorem rational_case :
    Two (first.E (11/2000)) 17238280 18759933 4439621
      (34782/100000) (34783/100000) := by
  have hn := between_squares (m:=6768261) (N:=45809366596969) (by norm_num) (by norm_num)
  have hw (x : ℝ) (hx : x ∈ Ioo (34782/100000) (34783/100000))
      (he : ((17238280:ℚ):ℝ)*x^2-((18759933:ℚ):ℝ)*x+((4439621:ℚ):ℝ) = 0) :
      Three.Window first x (11/2000) 1 := by
    obtain ⟨hl,hu⟩ := hx
    apply limits_one
    · constructor
      · exact Or.inl rfl
      all_goals norm_num [A,U,V,Three.Family.low,Three.Family.D,ell,len,first]
      all_goals linarith only [hl,hu]
    norm_num [V,U,A,first] at he ⊢
    linarith only [he]
  have hh := root_dimension (a:=17238280) (b:=18759933) (k:=4439621)
    (l:=34782/100000) (u:=34783/100000) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hn hw
  simpa using hh

theorem integer_case :
    Two (second.E (36/(72801-6))) 1021563415488 605022838303 80474229199
      (20170/100000) (20171/100000) := by
  have hn := between_squares (m:=192910655773) (N:=37214521111039770183361) (by norm_num) (by norm_num)
  have hw (x : ℝ) (hx : x ∈ Ioo (20170/100000) (20171/100000))
      (he : ((1021563415488:ℚ):ℝ)*x^2-((605022838303:ℚ):ℝ)*x+((80474229199:ℚ):ℝ) = 0) :
      Three.Window second x (36/(72801-6)) 1 := by
    obtain ⟨hl,hu⟩ := hx
    apply limits_one
    · constructor
      · exact Or.inr rfl
      all_goals norm_num [A,U,V,Three.Family.low,Three.Family.D,ell,len,second]
      all_goals linarith only [hl,hu]
    norm_num [V,U,A,second] at he ⊢
    linarith only [he]
  have hh := root_dimension (a:=1021563415488) (b:=605022838303) (k:=80474229199)
    (l:=20170/100000) (u:=20171/100000) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hn hw
  simpa using hh

theorem quadratics : Quadratics := ⟨rational_case,integer_case⟩

end Sumsets.Spectra.Degrees
