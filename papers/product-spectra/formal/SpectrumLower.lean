module

public import SpectrumLocal

/-! Discard any finite prefix. A lower limit gives a dimension bound even if the critical rate is never attained. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra
open Sumsets.Node Sumsets.MulGrid

variable {T L S U : ℕ → ℝ} {l M x d z W D : ℝ}

theorem frequent_tail {P : ℕ → Prop} (h : ∃ᶠ n in atTop, P n) (k : ℕ) :
    ∃ᶠ n in atTop, P (n+k) := by
  apply frequently_atTop.mpr
  intro i
  obtain ⟨j,hj,hh⟩ := frequently_atTop.mp h (i+k)
  exact ⟨j-k,by omega,by rwa [Nat.sub_add_cancel (by omega : k ≤ j)]⟩

theorem Low.tail {a : ℝ} (h : Low U a) (k : ℕ) : Low (fun n => U (n+k)) a :=
  ⟨fun b hb => (tendsto_add_atTop_nat k).eventually (h.1 b hb),
    fun b hb => frequent_tail (h.2 b hb) k⟩

theorem High.tail {a : ℝ} (h : High T a) (k : ℕ) : High (fun n => T (n+k)) a :=
  ⟨fun b hb => (tendsto_add_atTop_nat k).eventually (h.1 b hb),
    fun b hb => frequent_tail (h.2 b hb) k⟩

theorem RangeBounds.tail (r : RangeBounds T L l M) (k : ℕ) :
    RangeBounds (fun n => T (n+k)) (fun n => L (n+k)) l M :=
  ⟨r.1,fun n => r.2 (n+k)⟩

theorem Costs.tail (h : Costs T L S) (r : RangeBounds T L l M) (k : ℕ) :
    Costs (fun n => T (n+k)) (fun n => L (n+k)) (fun n => S (n+k)) := by
  refine ⟨h.bounds r _,?_⟩
  intro n
  dsimp only
  rw [show n+1+k=n+k+1 by omega]
  exact h.2 _

theorem Scores.tail (h : Scores T L U x) (r : RangeBounds T L l M) (hx : 1 ≤ x) (k : ℕ) :
    Scores (fun n => T (n+k)) (fun n => L (n+k)) (fun n => U (n+k)) x := by
  refine ⟨h.bounds r hx _,?_⟩
  intro n
  dsimp only
  rw [show n+1+k=n+k+1 by omega]
  exact h.2 _

variable {I : Set ℝ} {a : ℝ → ℝ}

theorem Prescribe.tail (h : Prescribe W I a T L) (r : RangeBounds T L l M) (k : ℕ) :
    Prescribe W I a (fun n => T (n+k)) (fun n => L (n+k)) := by
  refine ⟨h.1,h.2.1.tail k,?_⟩
  intro x hx
  obtain ⟨hx',U,hu,hU⟩ := h.2.2 x hx
  exact ⟨hx',_,hu.tail r hx' k,hU.tail k⟩

theorem local_large {v w : ℝ} (r : RangeBounds T L l M) (h : Costs T L S)
    (hp : Prescribe W I a T L) (hd : 0 < d) (hm : ∀ᶠ n in atTop, d ≤ rate T S n)
    (hv : v < w) : LargeAt d (levels W I a ∩ Ioo v w) := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp hm
  exact Cut.realise (r.tail k) (h.tail r k) (hp.tail r k) hd
    (fun n => hk (n+k) (Nat.le_add_left _ _)) hv

theorem realisation : Realisation := by
  intro W I a T L S l M d r h hp hd hm
  exact large_mono (local_large r h hp hd hm (show (0:ℝ) < 1 by norm_num)) inter_subset_left

theorem dim_of_smaller {A : Set ℝ} (h : ∀ b : ℝ, 0 < b → b < d → LargeAt b A) :
    ENNReal.ofReal d ≤ dimH A := by
  by_contra! hh
  obtain ⟨b,hb,he⟩ := exists_between (ENNReal.toReal_lt_of_lt_ofReal hh)
  have hp := ENNReal.toReal_nonneg.trans_lt hb
  exact (ENNReal.toReal_mono (ne_top_of_lt hh) (large_dim hp.le (h b hp he))).not_gt
    (by rwa [ENNReal.toReal_ofReal hp.le])

theorem dimension_lower : DimensionLower := by
  intro W I a T L S l M d r h hp hlim
  exact dim_of_smaller fun b hb he => realisation W I a T L S l M b r h hp hb (hlim.1 b he)

end Sumsets.Spectra
