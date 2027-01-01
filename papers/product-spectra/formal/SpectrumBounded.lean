module

public import SpectrumWalk

/-! Explicit finite length bounds for all positive rows of Proposition 5. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Finite
open Sumsets.Spectra.Many

variable {D : Data} {d j : ℝ} {n : ℕ}


theorem finish_respects : respects D (finish D d) := by
  rintro P Q h ⟨hf,hi,ht⟩
  refine ⟨h.floors hf,?_,?_⟩
  · rw [← h.time]; exact hi
  rw [← h.time,← h.cost]
  exact ht

theorem check_respects (hj : j ∈ D.I) (n : ℕ) :
    respects D (fun B => B.p = 1 ∧ B.floors D ∧ D.a j = B.V j ∧
      walk D d (cut D j) B n (finish D d)) := by
  rintro P Q h ⟨hp,hf,hv,hw⟩
  exact ⟨h.time.symm.trans hp,h.floors hf,hv.trans (h.height j hj),
    walk_respects finish_respects n h hw⟩

theorem bound_steps (hj : j ∈ D.I) (ha : 0 < D.a j) (h : D.growth^n * cut D j ≤ 1) :
    n ≤ limit D j := by
  have he := one_add_mul_le_pow (by linarith only [D.gt] : -2 ≤ D.growth-1) n
  rw [add_sub_cancel] at he
  have hb := he.trans ((le_div_iff₀ (cut_pos hj ha)).mpr h)
  have hh : (n:ℝ) ≤ (1/cut D j-1)/(D.growth-1) := by
    rw [le_div_iff₀ (sub_pos.mpr D.gt)]
    linarith only [hb]
  have hg := hh.trans (Nat.le_ceil _)
  unfold limit
  exact_mod_cast hg

theorem visit_iff (hj : j ∈ D.I) (ha : 0 < D.a j) : visit D d j ↔ Trip D d j := by
  constructor
  · rintro ⟨m,_,_,_,_,n,_,r,p,hr,hp,hc,hw⟩
    obtain ⟨B,hm,hb,hf,hv,hz⟩ := (walk_iff m (check_respects hj n)).mp hw
    obtain ⟨Q,hn,hq,hi,ht⟩ := (walk_iff n finish_respects).mp hz
    exact ⟨r,p,B,Q,m,n,hr,hp,hc,hm,hb,hf,hv.symm,hn,hq,hi,ht⟩
  rintro ⟨r,p,B,Q,m,n,hr,hp,hc,hm,hb,hf,hv,hn,hq,hi,ht⟩
  obtain ⟨hx,i,hi',ha',hy⟩ := counts D d j hj ha m n _ B Q hm hb hn hi
  have h₁ := bound_steps hj ha hx
  exact ⟨m,by omega,i,hi',ha',n,bound_steps hi' ha' hy,r,p,hr,hp,hc,
    (walk_iff m (check_respects hj n)).mpr ⟨B,hm,hb,hf,hv.symm,
      (walk_iff n finish_respects).mpr ⟨Q,hn,hq,hi,ht⟩⟩⟩

theorem bounded_iff : bounded D d ↔ Test D d :=
  and_congr_right fun _ => forall_congr' fun _ => forall_congr' fun hj =>
    forall_congr' fun ha => visit_iff hj ha

end Sumsets.Spectra.Finite
