module

public import SpectrumTest

/-! Rescale any terminal visit to time one. The cut must scale along with the record heights. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Many

variable {D : Data} {d r p u v k j : ℝ} {m n : ℕ} {B Q Z : Entry}

def Entry.shrink (Q : Entry) (k : ℝ) : Entry := ⟨Q.p/k, Q.J/k, fun i => Q.V i/k⟩

theorem shrink_begin :
    (beginAt D r p).shrink k = beginAt D (r/k) (p/k) := by
  simp [Entry.shrink,beginAt,mul_div_assoc]

theorem Entry.floors.shrink (h : Q.floors D) (hk : 0 < k) : (Q.shrink k).floors D := by
  intro i hi
  simp only [Entry.shrink,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (h i hi) hk.le

theorem Step.shrink (h : Step D d u B Q) (hk : 0 < k) (hv : v*k ≤ u) :
    Step D d v (B.shrink k) (Q.shrink k) := by
  obtain ⟨b,hp,hu,hl,ht,he,hf,hc,hj,hs⟩ := h
  refine ⟨b/k,div_pos hp hk,(le_div_iff₀ hk).mpr (hv.trans hu),?_,?_,
    div_le_div_of_nonneg_right he hk.le,hf.shrink hk,?_,?_,?_⟩
  · simpa [Entry.shrink,mul_div_assoc] using div_le_div_of_nonneg_right hl hk.le
  · simpa [Entry.shrink,mul_div_assoc] using div_le_div_of_nonneg_right ht hk.le
  · simp only [Entry.shrink,← add_div,← mul_div_assoc]
    exact div_le_div_of_nonneg_right hc hk.le
  · simp [Entry.shrink,hj,add_div,sub_div]
  intro i hi
  simp only [Entry.shrink,hs i hi,← mul_div_assoc,← sub_div]
  exact (show Monotone (fun x : ℝ => x/k) from fun _ _ h => div_le_div_of_nonneg_right h hk.le).map_max

theorem Chain.join (a : Chain D d u m B Q) (b : Chain D d u n Q Z) :
    Chain D d u (m+n) B Z := by
  induction b with
  | nil => exact a
  | snoc _ h ih => exact .snoc (ih a) h

theorem Chain.shrink (h : Chain D d u n B Q) (hk : 0 < k) (hv : v*k ≤ u) :
    Chain D d v n (B.shrink k) (Q.shrink k) := by
  induction h with
  | nil => exact .nil _
  | snoc _ h ih => exact .snoc ih (h.shrink hk hv)

theorem Chain.last_visit (h : Chain D d u n (beginAt D r p) Q)
    (hj : j ∈ D.I) (ha : 0 < D.a j) (hr : 0 < r) (hp : r ≤ p)
    (hk : 0 < Q.p) (hb : r ≤ cut D j * Q.p) (hu : cut D j * Q.p ≤ u)
    (hf : Q.floors D) (he : Q.V j = D.a j*Q.p)
    (ht : ∃ t, Permit D d t ∧ Q.J ≤ (2-d*(1+t))*Q.p) : Trip D d j := by
  have hh := h.shrink hk hu
  rw [shrink_begin] at hh
  have hone : (Q.shrink Q.p).p = 1 := div_self hk.ne'
  refine ⟨_,_,_,_,_,_,div_pos hr hk,div_le_div_of_nonneg_right hp hk.le,
    (div_le_iff₀ hk).mpr hb,hh,hone,hf.shrink hk,?_,.nil _,hf.shrink hk,⟨j,hj,ha,?_⟩,?_⟩
  · simp only [Entry.shrink,he,mul_div_cancel_right₀ _ hk.ne']
  · rw [hone,mul_one]
    exact Data.bound hj
  obtain ⟨t,hh',ht⟩ := ht
  refine ⟨t,hh',?_⟩
  rw [hone,mul_one]
  exact (div_le_iff₀ hk).mpr ht

end Sumsets.Spectra.Many
