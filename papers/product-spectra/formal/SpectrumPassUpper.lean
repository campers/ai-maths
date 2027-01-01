module

public import SpectrumPassTime

/-! The upper bound in Lemma 7. No loss at the closed endpoint q = ell times P. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Three
open Sumsets.Spectra.Many Family

variable {F : Family} {d c θ : ℝ} {n k : ℕ}

namespace Drive

variable (H : Drive F d c θ n) {v : ℝ}
include H

theorem z_cost : cost F.z c (F.T d θ n) = F.S d θ n := by
  have hh : c < F.T d θ n-F.z := by
    rw [← H.bill]
    exact lt_mul_of_one_lt_right H.cp ((H.tp n).trans H.expands)
  rw [cost,div_eq_iff (sub_pos.mpr hh).ne',← H.bill]
  linarith only [congrArg (fun m => c*m) H.last_cost]

theorem z_value : value F.z c (F.T d θ n) = d := by
  rw [value,H.z_cost,div_eq_iff (show 1+F.T d θ n ≠ 0 by linarith only [H.tp n])]
  linarith only [H.charge H.index]

/-- At any z record with a better budget the cost must be strictly below the last iterate. -/
theorem terminal (A : Orbit H.book v) (h : H.book.AtLeast v) (hv : d < v)
    {m : ℤ} (hm : A.marked F.z m) : A.S m < F.S d θ n := by
  by_contra! hs
  have hp := H.dp.trans hv
  let u := (2-A.peak F.z)/v-1
  have e : A.peak F.z + v*(1+u) = 2 := by
    dsimp [u]
    rw [add_sub_cancel,mul_div_cancel₀ _ hp.ne']
    ring
  have hb : u ≤ F.T d θ n := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [e,H.charge H.index,hs,A.at_most hm,mul_lt_mul_of_pos_right hv
      (show 0 < 1+F.T d θ n by linarith only [H.tp n])]
  have hc := A.peak_rate H.hz H.pz hm hp e
  have hu := Data.sep H.hz H.pz hc.1
  have hh := Duo.between hu (show 1 < u from by
    linarith only [H.yup,H.yz,H.pz,hu]) hb (H.bound le_rfl) hp.le hc.2
    ((endpoints h).1.2 _ H.hz H.pz).2
  rw [H.az,H.z_value] at hh
  exact hv.not_ge hh

theorem obstruction (h : H.book.AtLeast v) : v ≤ d := by
  by_contra! hv
  obtain ⟨A,hA⟩ := visit_limits _ _ h _ H.hy
  obtain ⟨m,hm,he,hb⟩ := A.event H.hz H.pz 0
  rw [H.az] at hb
  have hu := (le_div_iff₀' H.cp).mpr (hb.trans (H.carry A hA))
  exact (H.delay A hv hA n m hm (H.terminal A h hv he)).1.not_ge (hu.trans H.stop)

theorem upper (he : H.book.E.Nonempty) :
    dimH H.book.E ≤ ENNReal.ofReal d := by
  by_contra! hh
  obtain ⟨r,_,hl,hr⟩ := ENNReal.lt_iff_exists_real_btwn.mp hh
  exact hl.not_ge (ENNReal.ofReal_le_ofReal (H.obstruction (v:=r) ⟨he,hr.le⟩))

end Drive
end Sumsets.Spectra.Three
