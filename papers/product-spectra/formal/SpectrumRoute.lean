module

public import SpectrumEntries

/-! Separate the constraints which are linear in the history variables from the terminal comparison. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Alg
open Sumsets.Spectra.Many Polynomial

variable {d a b c x y z t i j r p : ℝ} {P Q B : Entry} {m n : ℕ} {D : Data} {L : Filter ℝ} {u f g : ℝ → ℝ} {R : Shift d L u}


/-- A visit with a specified last state, before imposing the final recovery condition. -/
@[expose] def Route (D : Data) (d j : ℝ) (Q : Entry) : Prop :=
  ∃ (r p : ℝ) (B : Entry) (m n : ℕ),
    0 < r ∧ r ≤ p ∧ r ≤ cut D j ∧
    Chain D d (cut D j) m (beginAt D r p) B ∧
    B.p = 1 ∧ B.floors D ∧ B.V j = D.a j ∧
    Chain D d (cut D j) n B Q ∧ Q.floors D ∧
    ∃ i ∈ D.I, 0 < D.a i ∧ D.a i * Q.p ≤ D.M i

theorem route_iff : Trip D d j ↔
    ∃ Q t, Route D d j Q ∧ Permit D d t ∧ Q.J ≤ (2-d*(1+t))*Q.p := by
  constructor
  · rintro ⟨r,p,B,Q,m,n,ha,hb,hc,h₁,he,hf,hj,h₂,hq,hl,t,ht,hh⟩
    exact ⟨Q,t,⟨r,p,B,m,n,ha,hb,hc,h₁,he,hf,hj,h₂,hq,hl⟩,ht,hh⟩
  rintro ⟨Q,t,⟨r,p,B,m,n,ha,hb,hc,h₁,he,hf,hj,h₂,hq,hl⟩,ht,hh⟩
  exact ⟨r,p,B,Q,m,n,ha,hb,hc,h₁,he,hf,hj,h₂,hq,hl,t,ht,hh⟩

theorem Route.pos (h : Route D d j Q) : 0 < Q.p := by
  obtain ⟨_,_,_,_,_,_,_,_,_,he,_,_,hh,_⟩ := h
  have hv := hh.bound
  rw [he,mul_one] at hv
  exact (pow_pos (zero_lt_one.trans D.gt) _).trans_le hv

theorem transfer (R : Shift d L u) (h : Inputs D) (hj : j ∈ D.I) (hs : Route D d j Q) :
    ∃ Q', R.Over D Q Q' ∧ ∀ᶠ y in L, Route D (u y) j (Q' y) := by
  obtain ⟨r,p,B,m,n,ha,hb,hc,h₁,he,hf,h₃,h₂,hq,i,hi,hi',hl⟩ := hs
  have ht := h.cutoff hj
  obtain ⟨B',hB,hm⟩ := Shift.transfer_chain h ht (R.initial h r p) h₁
  obtain ⟨Q',hQ,hn⟩ := Shift.transfer_chain h ht hB h₂
  have hv := (R.const (h.level hi)).mul hQ.time ((h.level hi).mem d)
  refine ⟨Q',hQ,?_⟩
  filter_upwards [R.zero.lt (R.keep r) ha,(R.keep r).le (R.keep p) hb,
    (R.keep r).le (R.const ht) hc,hm,hB.time.eq R.one he,hB.floors h hf,
    (hB.height _ hj).eq (R.const (h.level hj)) h₃,hn,hQ.floors h hq,hv.le (R.const (h.cap hi)) hl]
    with y e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ e₁₀
  exact ⟨_,_,_,_,_,e₁,e₂,e₃,e₄,e₅,e₆,e₇,e₈,e₉,i,hi,hi',e₁₀⟩

end Sumsets.Spectra.Alg
