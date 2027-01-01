module

public import ProductProfileQuestion
public import ProductWindowMass

/-! Only countably many boundary tests need to be removed from the window family. -/

public section
noncomputable section
open Set Filter
open scoped Topology
namespace Sumsets.MulGrid
open Sumsets.Sieve Sumsets.Node

open MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal MeasureTheory Pointwise
open Sumsets.Back

variable {r s d z a b : ℝ} {A B : Set ℝ} {w θ u v : ℝ}

@[expose] def lastOrder (r w θ : ℝ) : ℝ := r+r^2*θ/(w-r)

theorem last_gt (hr : 2 ≤ r) (hw : r < w) (hθ : w-1 ≤ θ) : r < lastOrder r w θ := by
  have h₀ : 0 < r := by linarith
  have h₁ : 0 < θ := by linarith
  have h₂ := sub_pos.mpr hw
  unfold lastOrder
  exact lt_add_of_pos_right _ (by positivity)

theorem last_rate (hr : 2 ≤ r) (hw : r < w) :
    Rate r (lastOrder r w θ) w = θ := by
  have hp : 0 < r := by linarith
  unfold Rate lastOrder
  field_simp
  ring

theorem rate_iff (hr : 2 ≤ r) (hw : r < w) :
    Rate r s w ≤ θ ↔ s ≤ lastOrder r w θ := by
  have hp : 0 < r := by linarith
  unfold Rate lastOrder
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),← sub_le_iff_le_add',
    le_div_iff₀ (sub_pos.mpr hw),mul_comm θ]

theorem last_mono (hr : 2 ≤ r) (hu : r ≤ u) (hw : u < w) (hθ : w-1 ≤ θ) :
    lastOrder r w θ ≤ lastOrder u w θ := by
  have hp : 0 < r := by linarith
  have ht : 0 < θ := by linarith
  unfold lastOrder
  refine add_le_add hu (div_le_div₀ (by positivity) ?_ (sub_pos.mpr hw) (by linarith))
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hu 2) ht.le

theorem last_null (hr : 2 ≤ r) (hw : r < w) (hθ : w-1 ≤ θ) :
    μH[D w θ] (Exact w \ (Exact r * Exact (lastOrder r w θ))) = 0 := by
  have hs := (last_gt hr hw hθ).le
  rcases hθ.eq_or_lt with he|he
  · rw [sdiff_eq_empty.mpr (low_inclusion hr (hr.trans hw.le) hs
      ((last_rate hr hw).trans_le he.ge)),measure_empty]
  have h : w-1 < Rate r (lastOrder r w θ) w := by rwa [last_rate hr hw]
  simpa only [last_rate hr hw] using (level_finite hr (hr.trans hw.le) hs h).2.2

@[expose] def passAll (w θ : ℝ) :=
  {z : ℝ | ∀ r s : ℝ, 2 ≤ r → r ≤ s → Rate r s w ≤ θ → z ∈ Exact r * Exact s}

theorem simultaneous_null (hw : 2 < w) (hθ : w-1 ≤ θ) :
    μH[D w θ] (Exact w \ passAll w θ) = 0 := by
  let I := {q : ℚ // 2 ≤ (q:ℝ) ∧ (q:ℝ) < w}
  let F (i : I) := Exact w \ (Exact (i.val:ℝ) * Exact (lastOrder i.val w θ))
  apply measure_mono_null _ (measure_iUnion_null (fun i : I =>
    show μH[D w θ] (F i) = 0 from last_null i.property.1 i.property.2 hθ))
  rintro x ⟨hx,hn⟩
  change ¬ ∀ r s : ℝ, 2 ≤ r → r ≤ s → Rate r s w ≤ θ → x ∈ Exact r * Exact s at hn
  push Not at hn
  obtain ⟨r,s,hr,hs,hlo,hmiss⟩ := hn
  have h := (missed_finite hr hw.le hs).subset (show x ∈ _ from ⟨hx,hmiss⟩)
  have hn := strict_rate hr hw.le hx h.2
  have hrw := (rate_data hr hw.le hs hn).1
  obtain ⟨t,K,ht,hk,hk',hh⟩ := h.2
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (lt_min ht hrw)
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hq'
  have h₀ := hr.trans hq.le
  have h₃ := (rate_iff hr hrw).mp hlo
  have h₄ := last_mono hr hq.le h₂ hθ
  refine mem_iUnion.mpr ⟨⟨q,h₀,h₂⟩,?_⟩
  change x ∈ Exact w \ (Exact (q:ℝ) * Exact (lastOrder q w θ))
  rw [missed_finite h₀ hw.le (last_gt h₀ h₂ hθ).le]
  exact ⟨hx,t,K,h₁,hk,hk'.trans_le (h₃.trans h₄),hh⟩

end Sumsets.MulGrid
