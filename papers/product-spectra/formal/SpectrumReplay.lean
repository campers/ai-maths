module

public import SpectrumHome

/-! Replay a certified list of jumps, including any gaps, at an arbitrary starting scale. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Many

variable {D : Data} {i j d t v w l u : ℝ} {s q r : State}

namespace Flow
open Data Relation

/-- The absolute heights are exact. Only the accumulated length carries an error. -/
structure Follows (D : Data) (v : ℝ) (P : Entry) (s : State) : Prop where
  stable : Stable D s
  pos : 0 < P.p
  price : s.S*P.p ≤ P.J+v*P.p
  height : ∀ i ∈ D.I, s.U i*P.p = P.V i

variable {P R : Entry} {c b : ℝ} {m : ℕ}

theorem resize (hs : 0 < w) (hr : 0 < u) (hc : l*w = u) (he : t*w = b) :
    (after s t l).U i*u = max (s.U i*w) (b-i*w) := by
  have hl := pos_of_mul_pos_left (hc ▸ hr : 0 < l*w) hs.le
  change max (s.U i) (t-i)/l * u = _
  rw [← hc,← mul_assoc,div_mul_cancel₀ _ hl.ne',max_mul_of_nonneg _ _ hs.le,sub_mul,he]

theorem advance (B : Budget D d v) (h : Follows D v P s) (hs : Step D d c P R)
    (hf : R.floors D) : ∃ q, Hop D d v s q ∧ Follows D v R q := by
  obtain ⟨b,hp,_,hl,hw,hr,_,hb,hj,hu⟩ := hs
  let t := b/P.p
  let l := R.p/P.p
  have ht : D.growth ≤ t := (le_div_iff₀ hp).mpr hl
  have ht' : t ≤ D.W := (div_le_iff₀ hp).mpr hw
  have hg := zero_lt_one.trans D.gt
  have hk : t ≤ l := div_le_div_of_nonneg_right hr hp.le
  have hl' := (hg.trans_le ht).trans_le hk
  have h₁ : t*P.p = b := div_mul_cancel₀ _ hp.ne'
  have h₂ : l*P.p = R.p := div_mul_cancel₀ _ hp.ne'
  have h₃ : P.p ≤ R.p := by linarith only [hl,hr,mul_le_mul_of_nonneg_right D.gt.le hp.le]
  have h₄ := hp.trans_le h₃
  let q := after s t l
  have hv (i) (hi : i ∈ D.I) : q.U i*R.p = R.V i := by
    rw [hu _ hi,← h.height _ hi]
    exact resize hp h₄ h₂ h₁
  have hc : Hop D d v s q := by
    refine proceed h.stable ht ht' hk ?_ ?_
    · apply le_of_mul_le_mul_right _ hp
      linarith only [hb,h.price,congrArg (d * ·) h₁]
    intro i hi
    have hm := hf i hi
    rw [← hv i hi] at hm
    have hu' := le_of_mul_le_mul_right hm h₄
    exact (le_div_iff₀ hl').mp hu'
  refine ⟨q,hc,hc.dst,h₄,?_,hv⟩
  have he : q.S*l = s.S+t-1 := hc.cost
  linarith only [h.price,hj,mul_le_mul_of_nonneg_left h₃ B.hv.le,
    congrArg (· * P.p) he,h₁,congrArg (q.S * ·) h₂]

theorem replay (B : Budget D d v) (h : Follows D v P s) (hc : Chain D d c m P R)
    (hf : R.floors D) : ∃ q, Goes D d v s q ∧ Follows D v R q := by
  induction hc with
  | nil => exact ⟨s,.refl,h⟩
  | snoc _ hs ih =>
    obtain ⟨p,hp,h₁⟩ := ih h (by obtain ⟨_,_,_,_,_,_,hg,_⟩ := hs; exact hg)
    obtain ⟨q,hq,h₂⟩ := advance B h₁ hs hf
    exact ⟨q,ReflTransGen.tail hp hq,h₂⟩

end Flow
end Sumsets.Spectra.Many
