module

public import SpectrumRoute

/-! Eliminate the only nonlinear product of two variable witnesses before moving the parameter. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Alg
open Sumsets.Spectra.Many Polynomial

variable {d a b c x y z t i j r p : ℝ} {P Q B : Entry} {m n : ℕ} {D : Data} {L : Filter ℝ} {u f g : ℝ → ℝ} {R : Shift d L u}


theorem below {P : ℝ → Prop} (h : ∀ᶠ y in 𝓝 x, P y) : ∃ q : ℚ, (q:ℝ) < x ∧ P q := by
  obtain ⟨l,u,hu,hh⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hu.1
  exact ⟨q,hq',hh ⟨hq,hq'.trans hu.2⟩⟩

/-- Keep a terminal cost in K. If it is outside K, reduce it slightly to a rational value. -/
theorem discount (h : Inputs D) (hj : j ∈ D.I) (hs : Route D d j Q) :
    ∃ Q', Route D d j Q' ∧ Q'.J/Q'.p ∈ K d ∧ Q'.J/Q'.p ≤ Q.J/Q.p := by
  by_cases he : Q.J/Q.p ∈ K d
  · exact ⟨Q,hs,he,le_rfl⟩
  obtain ⟨R,hr⟩ := alter hs.pos he
  obtain ⟨Q',hq,hu⟩ := transfer R h hj hs
  have hm : ∀ᶠ y in 𝓝 (Q.J/Q.p), Route D d j (Q' y) ∧ (Q' y).J/(Q' y).p = y := by
    filter_upwards [hu,hq.cost,hq.time] with y hy hc ht
    exact ⟨hy,(div_eq_iff hy.pos.ne').mpr (by rw [← hc,← ht,hr y])⟩
  obtain ⟨q,hq',hv,h₁⟩ := below hm
  exact ⟨_,hv,by rw [h₁];exact SubfieldClass.ratCast_mem _ q,h₁.le.trans hq'.le⟩

/-- Move to the largest ratio allowed by the cost. This ratio now belongs to K too. -/
theorem terminal (h : Inputs D) (hd : 0 < d) (hw : Permit D d D.W) (hp : Permit D d t)
    (hc : c ∈ K d) (hu : c ≤ 2-d*(1+t)) :
    ∃ v, v ∈ K d ∧ Permit D d v ∧ c ≤ 2-d*(1+v) := by
  by_cases he : c ≤ 2-d*(1+D.W)
  · exact ⟨_,h.time.mem _,hw,he⟩
  let v := (2-c)/d-1
  have hv : v ∈ K d :=
    (K d).sub_mem ((K d).div_mem ((K d).sub_mem (Rational.two.mem d) hc) (own d)) (K d).one_mem
  have hb : c = 2-d*(1+v) := by unfold v;field_simp;ring
  have hl : t ≤ v := le_of_mul_le_mul_left (a:=d) (by linarith only [hu,hb]) hd
  have hr : v ≤ D.W := le_of_mul_le_mul_left (a:=d) (by linarith only [he,hb]) hd
  exact ⟨v,hv,hp.between hw hd.le hl hr,hb.le⟩

theorem choose_terminal (h : Inputs D) (hd : 0 < d) (hw : Permit D d D.W)
    (hj : j ∈ D.I) (hs : Trip D d j) :
    ∃ Q t, Route D d j Q ∧ t ∈ K d ∧ Permit D d t ∧ Q.J ≤ (2-d*(1+t))*Q.p := by
  obtain ⟨Q,t,hq,ht,he⟩ := route_iff.mp hs
  obtain ⟨Q',hq',hc,hh⟩ := discount h hj hq
  obtain ⟨v,hv,hv',hl⟩ := terminal h hd hw ht hc (hh.trans ((div_le_iff₀ hq.pos).mpr he))
  exact ⟨_,v,hq',hv,hv',(div_le_iff₀ hq'.pos).mp hl⟩

end Sumsets.Spectra.Alg
