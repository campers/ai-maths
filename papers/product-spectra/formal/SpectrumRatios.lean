module

public import SpectrumVariational
public import SpectrumLower

/-! A positive normalised score bounds all total ratios. This removes the auxiliary upper bound on L. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra
open Sumsets.Node Sumsets.MulGrid

variable {T L S U : ℕ → ℝ} {l M x d z W D : ℝ}

variable {I : Set ℝ} {a : ℝ → ℝ}

theorem Template.control (h : Template W I a T L S) (ha : ∃ x ∈ I, 0 < a x) :
    ∃ l M, RangeBounds T L l M := by
  obtain ⟨x,hx,hp⟩ := ha
  obtain ⟨l,hl,ht⟩ := h.2.2.1
  obtain ⟨hx',U,_,hu,hh⟩ := h.2.2.2.2.2 x hx
  have hb n : U n ≤ 1 := by
    induction n with
    | zero => exact hu.1.2
    | succ n ih =>
      have hv := hl.trans_le ((ht n).1.trans (ht n).2)
      apply le_of_mul_le_mul_right _ (zero_lt_one.trans hv)
      rw [hu.2,one_mul]
      exact max_le (ih.trans hv.le) (by linarith only [(ht n).2,hx'])
  have hE : ∀ᶠ n in atTop, L n ≤ (W+1)/(a x/2) := by
    filter_upwards [h.2.1.1 _ (lt_add_one _),(tendsto_add_atTop_nat 1).eventually
      (hh.1 _ (half_lt_self hp))] with n hn hh'
    apply (le_div_iff₀ (half_pos hp)).mpr
    rw [mul_comm]
    have he := hl.trans_le ((ht n).1.trans (ht n).2)
    apply le_trans (mul_le_mul_of_nonneg_right (show a x/2 ≤ U (n+1) from hh')
      (zero_lt_one.trans he).le)
    rw [hu.2]
    exact max_le (by linarith only [hb n,h.1]) (by linarith only [hn,hx'])
  obtain ⟨M,hM⟩ := (isBoundedUnder_of_eventually_le hE).bddAbove_range
  exact ⟨l,M,hl,fun n => ⟨(ht n).1,(ht n).2,hM (mem_range_self n)⟩⟩

theorem Template.prescribe (h : Template W I a T L S) : Prescribe W I a T L := by
  refine ⟨h.1,h.2.1,?_⟩
  intro x hx
  obtain ⟨he,U,_,hs,hl⟩ := h.2.2.2.2.2 x hx
  exact ⟨he,U,hs,hl⟩

theorem rate_floor (r : RangeBounds T L l M) (h : Costs T L S) (n : ℕ) :
    1/(1+M) ≤ rate T S n := by
  have hp : 0 < 1+T n := by linarith only [r.low n]
  exact div_le_div₀ (by linarith only [(h.bounds r n).2]) (by linarith only [(h.bounds r n).2])
    hp (add_le_add_right ((r.2 n).2.1.trans (r.2 n).2.2) 1)

theorem local_lower : LocalLower := by
  rintro W I a ha d ⟨T,L,S,h,hl⟩
  obtain ⟨l,M,r⟩ := h.control ha
  have hM := (zero_lt_one.trans r.1).trans_le r.upper
  have hs := h.2.2.2.2.1
  have hd : 0 < d := by
    have he : 1/(1+M) ≤ d := by
      by_contra! hh
      obtain ⟨n,hn⟩ := (hl.2 _ hh).exists
      exact hn.not_ge (rate_floor r hs n)
    exact lt_of_lt_of_le (by positivity) he
  refine ⟨hd,?_⟩
  intro v w hv
  have hu (b : ℝ) (hb : 0 < b) (he : b < d) :=
    local_large r hs h.prescribe hb (hl.1 _ he) hv
  have hm := dim_of_smaller hu
  refine ⟨?_,hm⟩
  by_contra! he
  rw [he,dimH_empty] at hm
  exact (ENNReal.ofReal_pos.mpr hd).not_ge hm

end Sumsets.Spectra
