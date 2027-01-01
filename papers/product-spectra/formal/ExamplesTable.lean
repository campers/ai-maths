module

public import ExamplesTableRow

/-! Rational witnesses for the ten changes of formula in the first five rows. Calls to decide use the Lean kernel. -/

public section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Intervals
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

set_option maxHeartbeats 2700000 in
theorem first_five : FirstFive := by
  have cut197044 : switchBetween 1 second.ell 197043 := by
    have h := switch_ok (n:=1) (a:=414/95) (k:=197043) (d:=149729/742226)
      (by decide) (by decide +kernel)
    simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,ell_value] using h
  have cut226779 : switchBetween 2 1 226778 := by
    have h := switch_ok (n:=2) (a:=1/1) (k:=226778) (d:=145951/700392)
      (by decide) (by decide +kernel)
    simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,div_one] using h
  have cut987917 : switchBetween 2 second.ell 987916 := by
    have h := switch_ok (n:=2) (a:=414/95) (k:=987916) (d:=1973159/9468639)
      (by decide) (by decide +kernel)
    simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,ell_value] using h
  have cut1069106 : switchBetween 3 1 1069105 := by
    have h := switch_ok (n:=3) (a:=1/1) (k:=1069105) (d:=6559681/31112057)
      (by decide) (by decide +kernel)
    simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,div_one] using h
  have cut4658579 : switchBetween 3 second.ell 4658578 := by
    have h := switch_ok (n:=3) (a:=414/95) (k:=4658578) (d:=2062455/9782047)
      (by decide) (by decide +kernel)
    simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,ell_value] using h
  have cut4837054 : switchBetween 4 1 4837053 := by
    have h := switch_ok (n:=4) (a:=1/1) (k:=4837053) (d:=7043029/33263807)
      (by decide) (by decide +kernel)
    simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,div_one] using h
  have cut21078834 : switchBetween 4 second.ell 21078833 := by
    have h := switch_ok (n:=4) (a:=414/95) (k:=21078833) (d:=142386979/672485139)
      (by decide) (by decide +kernel)
    simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,ell_value] using h
  have cut21412542 : switchBetween 5 1 21412541 := by
    have h := switch_ok (n:=5) (a:=1/1) (k:=21412541) (d:=196888444976/928544304897)
      (by decide) (by decide +kernel)
    simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,div_one] using h
  have cut93313039 : switchBetween 5 second.ell 93313038 := by
    have h := switch_ok (n:=5) (a:=414/95) (k:=93313038) (d:=12481909803/58865852390)
      (by decide) (by decide +kernel)
    simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,ell_value] using h
  have cut93879803 : switchBetween 6 1 93879802 := by
    have h := switch_ok (n:=6) (a:=1/1) (k:=93879802) (d:=43980167324/207315037039)
      (by decide) (by decide +kernel)
    simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,div_one] using h
  have init : 0 < errorAt 1 1 66822 := by
    obtain ⟨hc,hq,_⟩ := large (N:=66822) le_rfl
    rw [errorAt,one_mul,sub_pos]
    exact (first_short hc).trans_le hq
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply row_ok (by decide) (by decide) (by decide)
    · simpa using init
    · norm_num
      exact cut197044
    · norm_num
      exact cut226779
  · apply row_ok (by decide) (by decide) (by decide)
    · convert cut226779.2 using 2
      norm_num
    · norm_num
      exact cut987917
    · norm_num
      exact cut1069106
  · apply row_ok (by decide) (by decide) (by decide)
    · convert cut1069106.2 using 2
      norm_num
    · norm_num
      exact cut4658579
    · norm_num
      exact cut4837054
  · apply row_ok (by decide) (by decide) (by decide)
    · convert cut4837054.2 using 2
      norm_num
    · norm_num
      exact cut21078834
    · norm_num
      exact cut21412542
  · apply row_ok (by decide) (by decide) (by decide)
    · convert cut21412542.2 using 2
      norm_num
    · norm_num
      exact cut93313039
    · norm_num
      exact cut93879803

end Sumsets.Spectra.IntegerFamily.Intervals
