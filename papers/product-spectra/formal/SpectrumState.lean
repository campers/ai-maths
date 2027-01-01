module

public import SpectrumEndpoints

/-! A transition keeps the score floors and pays the proposed dimension with a fixed tolerance. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Many

open Data Relation

/-- Incoming jump and multiplier, cost, and all current normalised heights. -/
structure State where
  T : ℝ
  L : ℝ
  S : ℝ
  U : ℝ → ℝ

namespace Flow

variable {D : Data} {i j d t v w l u : ℝ} {s q r : State}

@[expose] def after (s : State) (t l : ℝ) : State :=
  ⟨t,l,(s.S+t-1)/l,fun i => max (s.U i) (t-i)/l⟩

structure Stable (D : Data) (s : State) : Prop where
  bounds : s.S ∈ Icc (0:ℝ) 1
  band : ∀ i ∈ D.I, s.U i ∈ Icc (D.a i) (D.M i)

structure Hop (D : Data) (d v : ℝ) (s q : State) : Prop where
  src : Stable D s
  dst : Stable D q
  lower : D.growth ≤ q.T
  upper : q.T ≤ D.W
  len : q.T ≤ q.L
  pays : s.S + d*(1+q.T) ≤ 2+v
  cost : q.S*q.L = s.S + q.T - 1
  score : ∀ i ∈ D.I, q.U i*q.L = max (s.U i) (q.T-i)

structure Budget (D : Data) (d v : ℝ) : Prop where
  hd : 0 ≤ d
  hv : 0 < v
  test : Test D d

structure Ready (D : Data) (d v t : ℝ) (s : State) : Prop where
  stable : Stable D s
  ok : Permit D d t
  pays : s.S + d*(1+t) ≤ 2+v

structure Home (D : Data) (v : ℝ) (s : State) : Prop where
  stable : Stable D s
  price : s.S ≤ D.base+v
  last : s.T = D.W

@[expose] def Goes (D : Data) (d v : ℝ) (s q : State) :=
  ReflTransGen (Hop D d v) s q

@[expose] def Can (D : Data) (d v : ℝ) (s : State) :=
  ∃ q, Goes D d v s q ∧ Home D v q

theorem Hop.big (h : Hop D d v s q) : 1 < q.L := D.gt.trans_le (h.lower.trans h.len)
theorem Hop.pos (h : Hop D d v s q) : 0 < q.L := zero_lt_one.trans h.big
theorem Hop.max_len (h : Hop D d v s q) : q.L ≤ (D.W-D.x)/D.a D.x := by
  rw [le_div_iff₀ D.ap,mul_comm]
  apply (mul_le_mul_of_nonneg_right (h.dst.band D.x D.mem).1 h.pos.le).trans
  rw [h.score _ D.mem]
  apply max_le _ (by linarith only [h.upper])
  apply (h.src.band D.x D.mem).2.trans
  have he := mul_le_mul_of_nonneg_right D.wide.le (mp D.mem).le
  rwa [D.id_m,one_mul] at he

theorem proceed (hs : Stable D s) (ht : D.growth ≤ t) (hw : t ≤ D.W) (hl : t ≤ l)
    (hb : s.S + d*(1+t) ≤ 2+v) (hf : ∀ i ∈ D.I, D.a i*l ≤ max (s.U i) (t-i)) :
    Hop D d v s (after s t l) := by
  have h₁ := D.gt.trans_le ht
  have hp := zero_lt_one.trans (h₁.trans_le hl)
  refine ⟨hs,⟨?_,?_⟩,ht,hw,hl,hb,div_mul_cancel₀ _ hp.ne',fun _ _ => div_mul_cancel₀ _ hp.ne'⟩
  · change (s.S+t-1)/l ∈ Icc (0:ℝ) 1
    exact ⟨div_nonneg (by linarith only [hs.bounds.1,h₁]) hp.le,(div_le_one hp).mpr
      (by linarith only [hl,hs.bounds.2])⟩
  intro i hi
  change max (s.U i) (t-i) / l ∈ Icc (D.a i) (D.M i)
  refine ⟨(le_div_iff₀ hp).mpr (hf i hi),(div_le_iff₀ hp).mpr (max_le ?_ ?_)⟩
  · exact (hs.band i hi).2.trans
      (le_mul_of_one_le_right (mp hi).le (h₁.le.trans hl))
  apply le_trans _ (mul_le_mul_of_nonneg_left hl (mp hi).le)
  apply le_of_mul_le_mul_left _ D.wp
  rw [← mul_assoc,D.id_m]
  linarith only [mul_le_mul_of_nonneg_left hw (pos hi).le]

end Flow

end Sumsets.Spectra.Many
