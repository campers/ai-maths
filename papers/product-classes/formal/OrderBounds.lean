module

public import CoverCount
public import RationalOrders

/-! A very close first approximation delays the next distinct one. -/

public section
open Set Filter
namespace Sumsets

variable {z w θ C : ℝ}

theorem delay (hw : 2 < w) (hz : Scales z w θ C) {b : ℕ} (hb : 1 ≤ (b : ℝ))
    {a : ℤ} (he : z ≠ (a : ℝ)/b) (ha : |z-(a : ℝ)/b| ≤ 1/(b : ℝ)^w) :
    ∃ T : ℝ, (b : ℝ) ≤ T ∧ |z-(a : ℝ)/b| = 1/T^w ∧ T^(w-θ) ≤ 2*C*b := by
  let e := |z-(a : ℝ)/b|
  let T := (1/e)^w⁻¹
  have hw' : 0 < w := by linarith
  have hb' := zero_lt_one.trans_le hb
  have hp : 0 < e := abs_pos.mpr (sub_ne_zero.mpr he)
  have ht : 0 < T := by unfold T; positivity
  have heq : e = 1/T^w := by
    unfold T
    rw [Real.rpow_inv_rpow (by positivity) hw'.ne',one_div,one_div,inv_inv]
  have hbT : (b : ℝ) ≤ T := by
    change e ≤ _ at ha
    rw [heq,one_div_le_one_div (by positivity) (by positivity)] at ha
    exact (Real.rpow_le_rpow_iff hb'.le ht.le hw').mp ha
  obtain ⟨q,hq,hc,p,hd⟩ := hz T (hb.trans hbT)
  have hq' : (0 : ℝ) < q := ht.trans hq
  have hlt : |z-(p : ℝ)/q| < e := hd.trans_lt (heq ▸ one_div_lt_one_div_of_lt
    (by positivity) (Real.rpow_lt_rpow ht.le hq hw'))
  have hn : (a : ℝ)/b ≠ (p : ℝ)/q := fun h => hlt.ne (by unfold e; rw [h])
  have hg := Cover.gap hb' hq' hn
  have hu : |(a : ℝ)/b - (p : ℝ)/q| ≤ 2*e := by
    apply (abs_sub_le _ z _).trans
    rw [abs_sub_comm _ z]
    change e + _ ≤ _
    linarith only [hlt]
  have hh := hg.trans hu
  rw [heq,← mul_div_assoc, mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul] at hh
  refine ⟨T,hbT,heq,?_⟩
  rw [Real.rpow_sub ht,div_le_iff₀ (by positivity)]
  exact hh.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc hb'.le)
    (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring))

theorem slow (hw : 2 < w) (hθ : θ < w-1) (hz : z ∈ AllScales w θ) : ¬ Irrational z := by
  intro he
  obtain ⟨C,hC,hc⟩ := hz
  obtain ⟨L,hl,hp⟩ := ((eventually_ge_atTop 1).and
    ((tendsto_rpow_atTop (by linarith : 0 < w-θ-1)).eventually (eventually_gt_atTop (2*C)))).exists
  obtain ⟨b,hb,_,a,ha⟩ := hc L hl
  obtain ⟨T,ht,_,hg⟩ := delay hw hc (hl.trans hb.le)
    (a := a) (by simpa using he.ne_rational a (↑b)) ha
  have lt := (hb.trans_le ht)
  have ht' := zero_lt_one.trans_le (hl.trans lt.le)
  have hv := hp.trans_le (Real.rpow_le_rpow (zero_le_one.trans hl) lt.le (by linarith))
  rw [Real.rpow_sub ht',Real.rpow_one,lt_div_iff₀ ht'] at hv
  have hh := zero_lt_one.trans_le hC
  exact hv.not_ge (hg.trans (mul_le_mul_of_nonneg_left ht (by positivity)))

/-- At the limiting growth exponent every irrational point is uniformly
separated from the rationals at order w. -/
theorem floor_error (hw : 2 < w) (hc : 1 ≤ C) (hz : Scales z w (w-1) C)
    (hi : Irrational z) (b : ℕ) (hb : 1 ≤ b) (a : ℤ) :
    1/(2*C*b)^w ≤ |z-(a : ℝ)/b| := by
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hp := zero_lt_one.trans_le hb'
  have hw' : 0 < w := by linarith
  by_cases h : |z-(a : ℝ)/b| ≤ 1/(b : ℝ)^w
  · obtain ⟨T,ht,he,ha⟩ := delay hw hz hb' (a := a) (by simpa using hi.ne_rational a (↑b)) h
    rw [show w-(w-1) = 1 by ring,Real.rpow_one] at ha
    rw [he]
    have := hp.trans_le ht
    exact one_div_le_one_div_of_le (by positivity) (Real.rpow_le_rpow this.le ha hw'.le)
  · exact le_trans (one_div_le_one_div_of_le (by positivity)
      (Real.rpow_le_rpow hp.le (le_mul_of_one_le_left hp.le (by linarith)) hw'.le))
      (le_of_not_ge h)

theorem endpoint_exact (hw : 2 < w) (hz : z ∈ AllScales w (w-1)) (hi : Irrational z) :
    z ∈ W w := by
  obtain ⟨C,hc,hs⟩ := hz
  have hp := zero_lt_one.trans_le hc
  refine ⟨hi, ?_, ?_⟩
  · intro u hu
    by_contra! h
    have ht : Tendsto (fun b : ℕ => (b : ℝ)^(u-w)) atTop atTop :=
      (tendsto_rpow_atTop (sub_pos.mpr h)).comp tendsto_natCast_atTop_atTop
    obtain ⟨b,⟨a,_,he⟩,hf,hb⟩ := (Frequently.and_eventually hu
      ((ht.eventually (eventually_gt_atTop ((2*C)^w))).and (eventually_ge_atTop 1))).exists
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb
    have hh := (floor_error hw hc hs hi b hb a).trans_lt he
    rw [Real.mul_rpow (by positivity) hb'.le] at hh
    rw [Real.rpow_sub hb',lt_div_iff₀ (by positivity)] at hf
    exact hf.not_ge ((one_div_lt_one_div (by positivity) (by positivity)).mp hh).le
  · intro u hu
    by_contra! h
    obtain ⟨v,h₁,h₂⟩ := exists_between h
    have hv : v ∈ Orders z := by
      apply frequently_atTop.mpr
      intro n
      obtain ⟨q,hq,_,a,ha⟩ := hs (max 1 n) (le_max_left _ _)
      have hq' := (le_max_left _ _).trans_lt hq
      have hq'' := zero_lt_one.trans hq'
      refine ⟨q,by exact_mod_cast (le_max_right _ _).trans hq.le,a,
        by simpa using hi.ne_rational a (↑q),?_⟩
      exact ha.trans_lt (one_div_lt_one_div_of_lt (by positivity)
        (Real.rpow_lt_rpow_of_exponent_lt hq' h₂))
    exact h₁.not_ge (hu hv)

end Sumsets
