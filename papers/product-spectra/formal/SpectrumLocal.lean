module

public import SpectrumUniform

/-! Local realisation at a rate bounded below at every start. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Cut
open Sumsets.Node Sumsets.MulGrid Sumsets.Back

variable {T L U Y : ℕ → ℝ} {p : ℕ → Node} {l M x d z W D a X : ℝ} {q : ℚ}

theorem as_node (q : ℚ) : ∃ c : Node, c.x = (q:ℝ) ∧ c.Q = (q.den:ℝ) := by
  let m := Int.gcdA q.num q.den
  let n := Int.gcdB q.num q.den
  have hd : 0 < (q.den:ℤ) := by exact_mod_cast q.den_pos
  have h : 1 = q.num*m+q.den*n := by
    have hh := Int.gcd_eq_gcd_ab q.num q.den
    rw [Int.gcd_eq_natAbs,Int.natAbs_natCast,q.reduced.gcd_eq_one,Int.natCast_one] at hh
    exact hh
  let b := (m % (q.den:ℤ)).toNat
  have hb : (b:ℤ) = m % (q.den:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hd.ne')
  have hl : b ≤ q.den := by
    exact_mod_cast (show (b:ℤ) ≤ q.den by rw [hb];exact (Int.emod_lt_of_pos _ hd).le)
  let a := -n-q.num*(m/(q.den:ℤ))
  have he : |a*(q.den:ℤ)-q.num*(b:ℤ)| = 1 := by
    have hh : a*(q.den:ℤ)-q.num*(b:ℤ) = -1 := by
      rw [hb,show m % (q.den:ℤ) = m - q.den*(m/(q.den:ℤ)) from
        eq_sub_of_add_eq (Int.emod_add_mul_ediv _ _)]
      unfold a
      linarith only [h]
    rw [hh];norm_num
  refine ⟨⟨q.num,q.den,a,b,q.den_pos,hl,he⟩,?_,rfl⟩
  exact (rep q).symm

theorem start_inside {a b : ℝ} (hab : a < b) :
    ∃ c : Node, 1 < c.Q ∧ c.band 2 ⊆ Ioo a b := by
  obtain ⟨u,hu,h₁,h₂⟩ := exists_irrational_btwn hab
  have h : (2:ℝ) ∈ RationalOrders u := by
    refine (Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational hu).mono ?_
    intro q hq
    rw [mem_ofPred_eq,Real.rpow_two]
    exact le_of_lt hq
  have hf := (tendsto_rpow_atTop (by norm_num : 0 < (2:ℝ))).const_div_atTop 2
  obtain ⟨k,hk⟩ := eventually_atTop.mp ((hf.eventually
    (eventually_lt_nhds (lt_min (sub_pos.mpr h₁) (sub_pos.mpr h₂)))).and
      (eventually_ge_atTop 1))
  obtain ⟨q,hq,hq'⟩ := far_order (B:=k) (by norm_num) h
  obtain ⟨c,he,he'⟩ := as_node q
  rw [← he'] at hq
  rw [← he,← he'] at hq'
  obtain ⟨hh,_⟩ := hk _ hq.le
  have hp := c.positive
  refine ⟨c,?_,?_⟩
  · exact (hk _ le_rfl).2.trans_lt hq
  intro y hy
  have h₀ : |u-y| < min (u-a) (b-u) := by
    apply lt_of_le_of_lt _ (show 2/c.Q^(2:ℝ) < min (u-a) (b-u) from hh)
    have hv := c.band_iff.mp hy
    rw [abs_sub_comm] at hv
    exact (abs_sub_le u c.x y).trans ((add_le_add hq' hv).trans (by
      field_simp
      norm_num))
  rw [lt_min_iff,abs_lt,abs_lt] at h₀
  constructor <;> linarith

theorem realise {I : Set ℝ} {a : ℝ → ℝ} {S : ℕ → ℝ} {v w : ℝ}
    (r : RangeBounds T L l M) (h : Costs T L S) (hp : Prescribe W I a T L)
    (hd : 0 < d) (hm : ∀ n, d ≤ rate T S n) (hv : v < w) :
    LargeAt d (levels W I a ∩ Ioo v w) := by
  obtain ⟨c,hc,hs⟩ := start_inside hv
  obtain ⟨D,hD,g,hi,hg⟩ := encode r h hd hm c hc
  refine code_large hd.le g ?_ hi
  intro u
  obtain ⟨p,he,hb⟩ := hg u
  have ho := hb.ordinary hp.1 hp.2.1
  refine ⟨⟨ho,?_⟩,hs (by rw [← he];exact hb.2.1 0)⟩
  intro x hx
  obtain ⟨hx',U,hU,hU'⟩ := hp.2.2 x hx
  exact (hb.starts hD).uniform r hx' hU (irr hp.1 ho) hb.hits (hb.caps x) hU'

end Sumsets.Spectra.Cut
