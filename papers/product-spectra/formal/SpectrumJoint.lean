module

public import SpectrumBarrier
public import SpectrumPairQuestion

/-! The joint example at ordinary exponent five. The two separate upper bounds are both strict. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Example

variable {s t u : ℝ} {n : ℕ}

open Sumsets.MulGrid

theorem joint_rate {T L S U : ℕ → ℝ} {l M e : ℝ} (r : RangeBounds T L l M)
    (h : Costs T L S) (ht : High T 4) (hs : Scores T L U 3) (hb : Low U (1/6))
    (he : Low (rate T S) e)
    (ha : ∀ d : ℝ, 0 ≤ d → d < 3/7 → ∀ᶠ i in atTop, 2+d*L i ≤ T i) :
    e ≤ 23/99 := by
  by_contra! hhigh
  obtain ⟨u,hu,hu'⟩ := exists_between (lt_min (sub_pos.mpr hhigh) zero_lt_one)
  have hu₁ : u ≤ 1 := hu'.le.trans (min_le_right _ _)
  have hd : ∀ᶠ n in atTop, 23/99+u ≤ rate T S n :=
    he.1 _ (by linarith only [hu'.trans_le (min_le_left _ _)])
  have hf := ha (3/7-u/100) (by linarith only [hu₁]) (by linarith only [hu])
  have hl : ∀ᶠ n in atTop, 9/11-u/2 ≤ S n := by
    apply climbs (show 0 < u/4 by positivity)
    filter_upwards [ht.1 _ (show (4:ℝ) < 4+u/100 by linarith),hf] with n hn h₁
    exact near_floor hu (h.bounds r n) (r.grow n) (h.2 n) h₁ hn
  have hg : ∀ᶠ n in atTop, S n < 19/21-u := by
    apply escapes hu (fun n => (h.bounds r n).2)
    filter_upwards [hd,hf] with n hn h₁
    exact repel hu hu₁ (h.bounds r n).2 (h.bounds r (n+1)).1 (r.low n)
      (r.2 n).2.1 (h.2 n) h₁ hn
  obtain ⟨k,hk⟩ := eventually_atTop.mp (hl.and hf)
  obtain ⟨n,hn,hn',hh⟩ := ((hb.2 (1/6+u/100) (by linarith only [hu])).and_eventually
    (hg.and (eventually_gt_atTop k))).exists
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨h₀,h₁⟩ := hk n (by omega)
    have hv := mul_le_mul_of_nonneg_right hn.le (r.pos n).le
    rw [hs.2] at hv
    exact hn'.not_ge (visit hu (h.bounds r n) (r.grow n) (h.2 n) h₁ h₀
      ((le_max_right _ _).trans hv))

theorem joint_upper : dimH (two 4 2 3 (3/7) (1/6)) ≤ ENNReal.ofReal (23/99) := by
  let a (x : ℝ) := if x = 2 then (3:ℝ)/7 else 1/6
  have hf : First 4 {2,3} a 2 := by
    refine ⟨by simp,by norm_num,by norm_num,by norm_num [a],?_⟩
    intro y hy
    simp only [mem_insert_iff,mem_singleton_iff] at hy
    rcases hy with rfl|rfl <;> norm_num
  have hsub : two 4 2 3 (3/7) (1/6) ⊆ levels 4 {2,3} a := by
    rintro z ⟨hz,h₂,h₃⟩
    refine ⟨hz,?_⟩
    intro x hx
    simp only [mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with rfl|rfl
    · simpa [a] using h₂
    simpa [a] using h₃
  apply (dimH_mono hsub).trans
  apply upper_from_records hf
  intro T L S e ht he ha
  obtain ⟨l,M,r⟩ := ht.control ⟨2,hf.1,hf.2.2.2.1⟩
  obtain ⟨_,U,_,hu,hb⟩ := ht.2.2.2.2.2 3 (by simp)
  apply ENNReal.ofReal_le_ofReal
  exact joint_rate r ht.2.2.2.2.1 ht.2.1 hu (by simpa [a] using hb) he (by simpa [a] using ha)

theorem joint_size : size (two 4 2 3 (3/7) (1/6)) (23/99) :=
  ⟨by norm_num,le_antisymm joint_upper joint_lower,joint_large⟩

theorem joint_local (v w : ℝ) (h : v < w) :
    size (two 4 2 3 (3/7) (1/6) ∩ Ioo v w) (23/99) :=
  ⟨by norm_num,le_antisymm ((dimH_mono inter_subset_left).trans joint_upper)
    (large_dim (by norm_num) (local_joint v w h)),local_joint v w h⟩

end Sumsets.Spectra.Example
