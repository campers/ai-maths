module

public import SpectrumCode
public import SpectrumZero

/-! The strict record ordinary exponent from the isolated centres, using reduced rationals. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Cut
open Sumsets.Node Sumsets.MulGrid Sumsets.Back

variable {T L U Y : ℕ → ℝ} {p : ℕ → Node} {l M x d z W D a X : ℝ} {q : ℚ}

theorem far_order {w B : ℝ} (hw : 0 ≤ w) (hv : w ∈ RationalOrders z) :
    ∃ q : ℚ, B < q.den ∧ |z-(q:ℝ)| ≤ 1/(q.den:ℝ)^w := by
  obtain ⟨K,hK⟩ := exists_nat_gt B
  obtain ⟨b,hb,hf⟩ := (show {q : ℚ | |z-(q:ℝ)| ≤ 1/(q.den:ℝ)^w}.Infinite from hv
    ).exists_notMem_finite (finite_near z K)
  have h₀ : |z-(b:ℝ)| ≤ 1 := hb.trans
    ((one_div_le_one_div_of_le zero_lt_one (Real.one_le_rpow (den b) hw)).trans_eq one_div_one)
  exact ⟨b,hK.trans_le (Nat.cast_le.mpr (le_of_not_gt fun hh => hf ⟨h₀,hh.le⟩)),hb⟩

namespace Branch
variable (h : Branch z T L D p)
include h

theorem mono : StrictMono fun n => (p n).Q :=
  strictMono_nat_of_lt_succ fun n => (lt_add_one _).trans_le (h.2.2 n).grow

theorem diverges : Tendsto (fun n => (p n).Q) atTop atTop := by
  refine tendsto_atTop_mono (f:=fun n : ℕ => (n:ℝ)) ?_ tendsto_natCast_atTop_atTop
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (add_le_add_left ih 1).trans (h.2.2 n).grow

theorem identify (hq : (p 0).Q ≤ q.den) (hs : Strong z q) :
    ∃ n, (q:ℝ) = (p n).x ∧ (q.den:ℝ) = (p n).Q := by
  classical
  have he : ∃ n, (q.den:ℝ) < (p n).Q :=
    (h.diverges.eventually (eventually_gt_atTop _)).exists
  have hh := Nat.find_spec he
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find he ≠ 0 by
    intro h₁;rw [h₁] at hh;exact hq.not_gt hh)
  exact ⟨k,(h.2.2 k).unique z (h.2.1 _) q (le_of_not_gt (Nat.find_min he (by omega)))
    (by rw [hk] at hh; exact hh) hs⟩

theorem precision (n : ℕ) :
    1/(1000000000*(p n).Q^(T n+1)) ≤ |z-(p n).x| ∧
      |z-(p n).x| ≤ 1/(p n).Q^(T n+1) :=
  (h.2.2 n).precision z (h.2.1 (n+1))

theorem frequent {w : ℝ} (hw : ∃ᶠ i in atTop, w ≤ T i + 1) : w ∈ RationalOrders z := by
  intro hfin
  obtain ⟨B,hm⟩ := (Set.Finite.image (fun q : ℚ => (q.den:ℝ)) hfin).bddAbove
  obtain ⟨i,hi,ht⟩ := (hw.and_eventually (h.diverges.eventually (eventually_gt_atTop B))).exists
  obtain ⟨q,hq,hq'⟩ := primitive_den (p i)
  have hh : |z-(q:ℝ)| ≤ 1/(q.den:ℝ)^w := by
    rw [hq,hq']
    exact (h.precision i).2.trans (one_div_le_one_div_of_le
      (Real.rpow_pos_of_pos (p i).positive _) (Real.rpow_le_rpow_of_exponent_le (p i).one hi))
  exact ht.not_ge (hq' ▸ hm (show (q.den:ℝ) ∈ _ from ⟨q,hh,rfl⟩))

theorem ordinary (hw : 1 < W) (ht : High T W) : z ∈ Exact (1+W) := by
  constructor
  · intro v hv
    by_contra! hh
    obtain ⟨b,hb,hb'⟩ := exists_between (show W < v-1 by linarith)
    obtain ⟨k,hk⟩ := eventually_atTop.1 (ht.1 b hb)
    obtain ⟨B,hB⟩ := ((power_strong (show 2 < v by linarith)).and
      (((tendsto_rpow_atTop (show 0 < v-(b+1) by linarith)).eventually
      (eventually_gt_atTop 1000000000)).and (eventually_ge_atTop (p k).Q))).exists
    obtain ⟨q,hq,he⟩ := far_order (B:=B) (by linarith) hv
    obtain ⟨i,hx,hy⟩ := h.identify ((h.mono.monotone (Nat.zero_le k)).trans
      (hB.2.2.trans hq.le)) (hB.1 q hq.le z he)
    rw [hy] at hq
    rw [hx,hy] at he
    have hi := hk i (h.mono.le_iff_le.mp (hB.2.2.trans hq.le))
    have hp := (p i).positive
    have hr : 1000000000 < (p i).Q^(v-(b+1)) :=
      hB.2.1.trans_le (Real.rpow_le_rpow (by linarith only [hB.2.2,(p k).positive])
        hq.le (by linarith))
    rw [Real.rpow_sub hp,lt_div_iff₀ (by positivity)] at hr
    have hl := (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (p i).one (add_le_add_left hi 1))
        (by norm_num : (0:ℝ) ≤ 1000000000)).trans_lt hr
    exact (h.precision i).1.not_gt (he.trans_lt (one_div_lt_one_div_of_lt (by positivity) hl))
  intro v hv
  by_contra! hh
  obtain ⟨b,hb,hb'⟩ := exists_between (show v-1 < W by linarith)
  have he : 1+b ∈ RationalOrders z := h.frequent ((ht.2 b hb').mono
    (fun i hi => show 1+b ≤ T i + 1 by linarith only [hi]))
  linarith only [hb,hv he]

end Branch
end Sumsets.Spectra.Cut
