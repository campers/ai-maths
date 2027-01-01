module

public import SpectrumOpenWindow
public import SpectrumEvaluate
public import SpectrumTripleCriterion

/-! Nonconstancy and the interval of attained third values. Constancy would force the denominator to be a unit. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.AllDegrees
open Polynomial Sumsets.Spectra.Three Sumsets.Spectra.Three.Family

variable {d : ℝ} {n : ℕ}


theorem inside {c : ℝ} (H : Three.Window first d c n) : d ∈ domain := ⟨H.lo.le,H.hi.le⟩

theorem two_values {l u : ℝ} (hn : 1 ≤ n) (hl : l < u) (hd : Ioo l u ⊆ domain) :
    ∃ v ∈ Ioo l u, ∃ w ∈ Ioo l u, height n v < height n w := by
  by_contra! hh
  obtain ⟨z,hz⟩ := nonempty_Ioo.mpr hl
  have hi : InjOn coord (Ioo l u) := by
    intro x hx y hy he
    exact (recover (hd hx)).symm.trans
      ((congrArg (fun v => v/(1+v)) he).trans (recover (hd hy)))
  let f := algebraMap ℚ ℝ
  have he : (U n).map f = C (height n z)*(V n).map f := by
    apply eq_of_infinite_eval_eq
    refine ((Ioo_infinite hl).image hi).mono ?_
    rintro _ ⟨v,hv,rfl⟩
    have heq : height n v = height n z := le_antisymm (hh z hz v hv) (hh v hv z hz)
    simp only [mem_ofPred_eq,eval_mul,eval_C,f,eval_map_algebraMap,eval_U (hd hv),heq]
  have hc : IsCoprime ((V n).map f) ((U n).map f) :=
    (reduced_pair n).symm.map (mapRingHom f)
  have hz' := natDegree_eq_zero_of_isUnit (hc.isUnit_of_dvd (he.symm ▸ dvd_mul_left _ _))
  rw [natDegree_map] at hz'
  exact (lt_of_lt_of_le hn (profile n).2).ne' hz'

/-- All interior heights are attained in an open interval where the cost bounds hold. -/
theorem image_interval (hn : 1 ≤ n) :
    ∃ l u : ℝ, 0 < l ∧ l < u ∧ ∀ c ∈ Ioo l u,
      ∃ d, height n d = c ∧ ∀ᶠ x in 𝓝 d, Three.Window first x (height n x) n := by
  obtain ⟨e,f,hef,hf⟩ := interval hn
  have hd : Ioo e f ⊆ domain := fun _ hx => inside (hf _ hx)
  obtain ⟨v,hv,w,hw,hvw⟩ := two_values hn hef hd
  refine ⟨height n v,height n w,(hf v hv).cp,hvw,?_⟩
  intro c hc
  have hu := ordConnected_Ioo.uIcc_subset hv hw
  obtain ⟨d,hd',he⟩ := intermediate_value_uIcc ((cont_height n).mono (hu.trans hd))
    (show c ∈ uIcc (height n v) (height n w) from
      (uIcc_of_le hvw.le).symm ▸ Ioo_subset_Icc_self hc)
  refine ⟨d,he,?_⟩
  filter_upwards [Ioo_mem_nhds (hu hd').1 (hu hd').2] with x hx
  exact hf x hx

end Sumsets.Spectra.AllDegrees
