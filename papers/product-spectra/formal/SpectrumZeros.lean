module

public import SpectrumTrips

/-! Zero values require a growing number of repetitions. Each positive value is visited exactly. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Many

variable {D : Data} {i j d t v w l u : ℝ} {s q r : State}

namespace Flow
open Data Relation

theorem zeros (B : Budget D d v) (h : Home D v s)
    (hj : j ∈ D.I) (hz : D.a j = 0) {e : ℝ} (he : 0 < e) :
    ∃ q, Goes D d v s q ∧ Stable D q ∧ q.U j ≤ e ∧ Can D d v q := by
  have hw := B.test.1.2 _ hj hz
  have hg := zero_lt_one.trans D.gt
  have hc := sub_nonneg.mpr (div_le_self B.hv.le D.gt.le)
  have aux (m : ℕ) : ∃ q, Goes D d v s q ∧ Ready D d v j q ∧
      q.U j ≤ (1/D.growth)^m := by
    induction m with
    | zero =>
      refine ⟨s,.refl,⟨h.stable,hw,?_⟩,?_⟩
      · linarith only [(h.ready B.test.1.1).pays,mul_le_mul_of_nonneg_left hw.1 B.hd]
      rw [pow_zero]
      exact (h.stable.band _ hj).2.trans (mlt hj).le
    | succ m ih =>
      obtain ⟨p,hp,hr,hu⟩ := ih
      obtain ⟨q,hq,ht,hh⟩ := next B hr le_rfl hw.1 (by simpa using hc)
      have hs := hq.score j hj
      rw [ht,sub_self,max_eq_left ((ann hj).trans (hr.stable.band _ hj).1)] at hs
      refine ⟨q,ReflTransGen.tail hp hq,hh,?_⟩
      rw [pow_succ,← div_eq_mul_one_div]
      apply le_of_mul_le_mul_right _ hq.pos
      rw [hs]
      exact hu.trans ((div_le_iff₀ hq.pos).mp
        (div_le_div_of_nonneg_left (by positivity) hg (hq.lower.trans hq.len)))
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one he ((div_lt_one hg).mpr D.gt)
  obtain ⟨q,hq,hr,hu⟩ := aux k
  exact ⟨q,hq,hr.stable,hu.trans hk.le,can B hr⟩

theorem visit (B : Budget D d v) (h : Home D v s)
    (hj : j ∈ D.I) {e : ℝ} (he : 0 < e) :
    ∃ q, Goes D d v s q ∧ Stable D q ∧ q.U j ≤ D.a j+e ∧ Can D d v q := by
  rcases (ann hj).eq_or_lt with hz|ha
  · rw [← hz,zero_add]
    exact zeros B h hj hz.symm he
  obtain ⟨q,hq,hs,hv,hc⟩ := positive B h hj ha
  exact ⟨q,hq,hs,hv.le.trans (le_add_of_nonneg_right he.le),hc⟩

theorem join {X : Type} {R : X → X → Prop} {a b c : X} (hm : Path.Move R a b)
    (hh : ReflTransGen R b c) : Path.Move R a c := by
  rcases hh.cases_tail with rfl|⟨u,hu,hc⟩
  · exact hm
  obtain ⟨q,hq,he⟩ := hm
  exact ⟨u,(hq.tail he).trans hu,hc⟩

end Flow
end Sumsets.Spectra.Many
