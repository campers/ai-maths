module

public import SpectrumBandPast

/-! Start at the common reset. The first argument also admits a separate visit at time one. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Bands
open Sumsets.Spectra.Many

variable {c t u w : ℝ} {F : Family} {P R : Entry} {m k : ℕ}


theorem endpoints (F : Family) : Endpoints F.data 0 := by
  constructor
  · refine ⟨le_rfl,fun i hi ha => ⟨Data.supply hi,?_⟩⟩
    have he := (one_value _ i _ (Data.one hi) (Data.below hi)).2 ha.le (Data.bound hi)
    exact he.1.le
  intro i hi hz
  norm_num [Family.data] at hi
  rcases hi with rfl|rfl|rfl <;> norm_num [Family.data,Family.row] at hz <;> linarith [F.pos]

theorem accepted (j : ℝ)
    {r p : ℝ} (hr : 0 < r) (hp : r ≤ p) (hc : r ≤ cut F.data j)
    (h : Chain F.data 0 (cut F.data j) m (beginAt F.data r p) P)
    (ht : P.p = 1) (hf : P.floors F.data) (he : P.V j = F.data.a j)
    (hu : P.J ≤ P.p) : Trip F.data 0 j := by
  refine ⟨r,p,P,P,_,0,hr,hp,hc,h,ht,hf,he,.nil _,hf,
    ⟨_,F.data.mem,F.data.ap,by rw [ht,mul_one];exact Data.bound F.data.mem⟩,
    _,(endpoints F).1,?_⟩
  linarith only [ht,hu]

theorem first (F : Family) : Trip F.data 0 1 := by
  apply accepted (F:=F) 1 (by norm_num : (0:ℝ) < 4/5)
    (by norm_num : (4:ℝ)/5 ≤ 1) F.first_cut.ge (.nil _) rfl
  · intro i hi
    norm_num [Family.data] at hi
    rcases hi with rfl|rfl|rfl <;>
      norm_num [Family.data,Family.row,beginAt,Data.M] <;> linarith [F.cap]
  · norm_num [Family.data,Family.row,beginAt,Data.M]
  norm_num [beginAt,F.init,Family.data,Data.base,cost,Family.row]

/-- Prefix including the reset at c. Its two larger heights remain fixed throughout. -/
@[expose] def Reach (F : Family) (u : ℝ) : Prop :=
  ∃ p m R, F.c ≤ p ∧ Chain F.data 0 F.c m (beginAt F.data F.c p) R ∧
    R.p = u ∧ R.floors F.data ∧ R.V 3 = F.c/2 ∧ R.V 4 = F.c/3 ∧ R.J ≤ R.p

theorem floors {P : Entry} (hu : P.p ≤ 1) (ha : 2/3*P.p ≤ P.V 1)
    (hb : P.V 3 = F.c/2) (hc : P.V 4 = F.c/3) : P.floors F.data := by
  intro i hi
  have hh := mul_le_mul_of_nonneg_left hu F.pos.le
  norm_num [Family.data] at hi
  rcases hi with rfl|rfl|rfl <;> norm_num [Family.data,Family.row] <;> linarith

theorem start (hl : F.c ≤ u) (hr : u ≤ 5*F.c/4) (hu : u ≤ 1) : Reach F u := by
  let P := beginAt F.data F.c u
  have hb : P.V 3 = F.c/2 := by norm_num [P,beginAt,Data.M,Family.data];ring
  have hc : P.V 4 = F.c/3 := by norm_num [P,beginAt,Data.M,Family.data];ring
  refine ⟨u,0,P,hl,.nil _,rfl,floors hu ?_ hb hc,hb,hc,?_⟩
  · norm_num [P,beginAt,Data.M,Family.data]
    linarith only [hr]
  norm_num [P,beginAt,Family.data,Data.base,cost,Family.row]
  linarith only [hl,F.pos]

end Sumsets.Spectra.Bands
