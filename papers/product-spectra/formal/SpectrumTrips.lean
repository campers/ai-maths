module

public import SpectrumReplay

/-! Insert one maximal jump, realise a positive visit exactly and retain a path home. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Many

variable {D : Data} {i j d t v w l u : ℝ} {s q r : State}

namespace Flow
open Data Relation

theorem ignite (B : Budget D d v) (h : Home D v s) {a p : ℝ}
    (ha : 0 < a) (hp : a ≤ p) (hf : (beginAt D a p).floors D) :
    ∃ q, Hop D d v s q ∧ Follows D v (beginAt D a p) q := by
  let e := a/D.W
  have he := div_pos ha D.wp
  have hw : D.W*e = a := mul_div_cancel₀ _ D.wp.ne'
  have hl : e ≤ a := div_le_self ha.le D.wide.le
  let P : Entry := ⟨e,D.base*e,fun i => s.U i*e⟩
  have hh : Follows D v P s :=
    ⟨h.stable,he,by
      change s.S*e ≤ D.base*e+v*e
      rw [← add_mul];exact mul_le_mul_of_nonneg_right h.price he.le,fun _ _ => rfl⟩
  refine advance (P:=P) (c:=0) B hh ⟨a,he,ha.le,?_,hw.ge,hp,?_,?_,?_,?_⟩ hf
  · exact (mul_le_mul_of_nonneg_right D.limit he.le).trans_eq hw
  · exact fun i hi => mul_le_mul_of_nonneg_right (h.stable.band _ hi).1 he.le
  · change D.base*e + d*(e+a) ≤ 2*e
    linarith only [mul_le_mul_of_nonneg_right (base_ready B.test.1.1) he.le,congrArg (d * ·) hw]
  · change (D.base+D.W-1)/D.W*a = D.base*e+a-e
    unfold e
    field_simp [D.wp.ne']
  intro i hi
  change D.M i*a = max (s.U i*e) (a-i*e)
  have hh' : D.M i*a = a-i*e := by
    linarith only [congrArg (· * e) (D.id_m i),congrArg (D.M i * ·) hw,hw]
  rw [← hh',max_eq_right]
  exact mul_le_mul (h.stable.band _ hi).2 hl he.le (mp hi).le

theorem before {P R : Entry} {c : ℝ} {m : ℕ} (h : Chain D d c m P R) (hf : R.floors D) :
    P.floors D := by
  induction h with
  | nil => exact hf
  | snoc _ hs ih =>
    obtain ⟨_,_,_,_,_,_,hg,_⟩ := hs
    exact ih hg

theorem positive (B : Budget D d v) (h : Home D v s) (hj : j ∈ D.I) (ha : 0 < D.a j) :
    ∃ q, Goes D d v s q ∧ Stable D q ∧ q.U j = D.a j ∧ Can D d v q := by
  obtain ⟨a,p,R,Q,m,n,ha',hp,_,hl,hr,hf,he,hu,hq,_,t,ht,hh⟩ := B.test.2 _ hj ha
  obtain ⟨z,hz,hz'⟩ := ignite B h ha' hp (before hl hf)
  obtain ⟨q,hm,hv⟩ := replay B hz' hl hf
  obtain ⟨r,hg,hf'⟩ := replay B hv hu hq
  have hd : Ready D d v t r := by
    refine ⟨hf'.stable,ht,le_of_mul_le_mul_right ?_ hf'.pos⟩
    linarith only [hf'.price,hh]
  obtain ⟨r',hr',hh'⟩ := can B hd
  refine ⟨q,ReflTransGen.head hz hm,hv.stable,?_,r',ReflTransGen.trans hg hr',hh'⟩
  have hk := hv.height _ hj
  rwa [hr,mul_one,he] at hk

end Flow
end Sumsets.Spectra.Many
