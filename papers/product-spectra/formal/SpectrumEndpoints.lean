module

public import SpectrumCounts
public import SpectrumSolve
public import SpectrumBase

/-! Check the endpoints via the one- and two-argument dimension bounds. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Many

variable {D : Data} {i j d t v w : ℝ}

open Data

theorem Permit.growth (h : Permit D d t) : D.growth ≤ t :=
  grows (by linarith only [(h.2 _ D.mem D.ap).1]) le_rfl

theorem Permit.tall (h : Permit D d t) : 1 < t := D.gt.trans_le h.growth

theorem Permit.between (h : Permit D d v) (hw : Permit D d D.W)
    (hd : 0 ≤ d) (hl : v ≤ t) (hr : t ≤ D.W) : Permit D d t := by
  refine ⟨hr,fun i hi ha => ?_⟩
  obtain ⟨ha',hp⟩ := h.2 i hi ha
  exact ⟨by linarith only [ha',mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr (small hi).le)],Duo.between (sep hi ha ha') h.tall hl hr hd hp (hw.2 i hi ha).2⟩

theorem endpoint (h : D.AtLeast d) : Permit D d D.W := by
  refine ⟨le_rfl,fun i hi _ => ⟨supply hi,?_⟩⟩
  have he := (one_value D.W i (D.a i) (Data.one hi) (below hi)).2 (ann hi) (bound hi)
  have hs : D.E ⊆ one D.W i (D.a i) := fun _ hz => ⟨hz.1,hz.2 i hi⟩
  exact (ENNReal.ofReal_le_ofReal_iff he.1.le).mp
    (h.2.trans ((dimH_mono hs).trans_eq he.2.1))

theorem endpoint_zero (h : D.AtLeast d) (hj : j ∈ D.I) (hz : D.a j = 0) : Permit D d j := by
  refine ⟨(below hj).le,fun i hi ha => ?_⟩
  have hh : i < j := by
    rcases lt_trichotomy i j with h|rfl|h
    · exact h
    · exact False.elim (ha.ne' hz)
    have hp := (D.pair j hj i hi h).2
    rw [hz,zero_div] at hp
    exact False.elim ((div_pos ha (sub_pos.mpr (below hi))).not_ge hp)
  have hp : Duo.Allowed D.W i j (D.a i) (D.a j) :=
    ⟨Data.one hi,hh,below hj,ha,bound hi,ann hj,D.pair i hi j hj hh⟩
  have ht : Duo.turn i j (D.a i) (D.a j) = j := by
    apply mul_right_cancel₀ hp.gap.ne'
    linarith only [hp.turn_eq,congrArg (i * ·) hz,congrArg (j * ·) hz]
  have ht' := hp.position hp.g_pos ht.le
  have hb := hp.at_zero hz
  have hu := le_antisymm (ht'.1.mpr hb.ge) (ht'.2.mpr hb.le)
  have hs : D.E ⊆ two D.W i j (D.a i) (D.a j) := fun _ he => ⟨he.1,he.2 i hi,he.2 j hj⟩
  have he := (ENNReal.ofReal_le_ofReal_iff hp.positive.le).mp
    (h.2.trans ((dimH_mono hs).trans_eq hp.pair))
  rw [Duo.answer,hu] at he
  exact ⟨hp.cap_at ht.le,he.trans (min_le_right _ _)⟩

theorem endpoints (h : D.AtLeast d) : Endpoints D d :=
  ⟨endpoint h,fun _ => endpoint_zero h⟩

end Sumsets.Spectra.Many
