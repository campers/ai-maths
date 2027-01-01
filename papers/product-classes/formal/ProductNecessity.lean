module

public import BlockMatching

/-! Inversion preserves exact exponents. A matched block prevents a dilation
from taking sufficiently well approximable numbers to the lower class. -/

public section
noncomputable section
open Set Filter
open scoped Pointwise Topology
namespace Sumsets.MulGrid

/-- For a sufficiently good approximation m/b, the reciprocal has denominator
|m| comparable to b, and the same order of approximation up to a constant. -/
private theorem inv_transfer {x t : ℝ} (hx : Irrational x) (ht : 0 < t)
    (h : t ∈ Orders x) : LiouvilleWith t x⁻¹ := by
  have hx' := abs_pos.mpr hx.ne_zero
  have hhalf : 0 < |x|/2 := by positivity
  refine ⟨(|x|+1)^t / (|x| * (|x|/2)), frequently_atTop.mpr ?_⟩
  intro n
  have hlim : Tendsto (fun b : ℕ => 1 / (b : ℝ)^t) atTop (𝓝 0) :=
    ((tendsto_rpow_atTop ht).comp tendsto_natCast_atTop_atTop).const_div_atTop 1
  have hsmall := hlim.eventually (eventually_lt_nhds (lt_min hhalf zero_lt_one))
  have hlarge : ∀ᶠ b : ℕ in atTop, (n : ℝ) / (|x|/2) ≤ b :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  obtain ⟨b,⟨m,_,hm⟩,hs,hl,hb⟩ :=
    (Frequently.and_eventually h
      (hsmall.and (hlarge.and (eventually_gt_atTop 0)))).exists
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  let u := (m : ℝ) / b
  have hnear : |x-u| < min (|x|/2) 1 := hm.trans hs
  have hu₁ : |x|/2 ≤ |u| := by
    linarith only [abs_sub_abs_le_abs_sub x u,(lt_min_iff.mp hnear).1]
  have hu₂ : |u| ≤ |x|+1 := by
    linarith only [abs_sub_abs_le_abs_sub u x,abs_sub_comm x u,(lt_min_iff.mp hnear).2]
  have hu := hhalf.trans_le hu₁
  have he : (m.natAbs : ℝ) = |u| * b := by
    rw [Nat.cast_natAbs, Int.cast_abs, ← abs_of_pos hb', ← abs_mul]
    unfold u
    rw [div_mul_cancel₀ _ hb'.ne']
  have hden : 0 < (m.natAbs : ℝ) := he.symm ▸ mul_pos hu hb'
  have hm' : (m : ℝ) ≠ 0 := by
    rw [Nat.cast_natAbs, Int.cast_abs] at hden
    exact abs_pos.mp hden
  let a := (b : ℤ)*m.sign
  have ha : (a : ℝ) / m.natAbs = u⁻¹ := by
    unfold u a
    rw [inv_div, div_eq_div_iff hden.ne' hm', Int.cast_mul, Int.cast_natCast,
      mul_assoc, ← Int.cast_mul, Int.sign_mul_self, Int.cast_natCast]
  refine ⟨m.natAbs,?_,a,?_,?_⟩
  · rw [← Nat.cast_le (α := ℝ), he, mul_comm]
    exact ((div_le_iff₀ hhalf).mp hl).trans (mul_le_mul_of_nonneg_left hu₁ hb'.le)
  · simpa only [Int.cast_natCast] using hx.inv.ne_rational a (↑m.natAbs)
  rw [ha, inv_sub_inv hx.ne_zero (abs_pos.mp hu), abs_div, abs_mul, abs_sub_comm u x]
  calc
    _ < 1/(b : ℝ)^t / (|x| * (|x|/2)) :=
      div_lt_div₀ hm (mul_le_mul_of_nonneg_left hu₁ hx'.le) (by positivity) (by positivity)
    _ = (|x|+1)^t / (|x| * (|x|/2)) / ((|x|+1)*(b : ℝ))^t := by
      rw [Real.mul_rpow (by positivity) hb'.le]
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (Real.rpow_le_rpow (by positivity) (he.le.trans
        (mul_le_mul_of_nonneg_right hu₂ hb'.le)) ht.le)

theorem inv_order {x s : ℝ} (hs : 2 ≤ s) (h : x ∈ W s) : x⁻¹ ∈ W s := by
  refine ⟨h.1.inv, ?_, ?_⟩
  · intro t ht
    by_contra! hg
    obtain ⟨v,hv,hv'⟩ := exists_between hg
    have he := below_order (inv_transfer h.1.inv (by linarith) ht) hv'
    rw [inv_inv] at he
    exact hv.not_ge (h.2.1 he)
  · intro t ht
    by_contra! hg
    obtain ⟨v,hv,hv'⟩ := exists_between hg
    obtain ⟨u,hu,hu'⟩ := exists_between (max_lt hv' (by linarith : 0 < s))
    have he := inv_transfer h.1 ((le_max_right v 0).trans_lt hu) (order_of_exact h hu')
    exact hv.not_ge (ht (below_order he ((le_max_left v 0).trans_lt hu)))

theorem inv_liouville {x : ℝ} (h : Liouville x) : Liouville x⁻¹ := by
  apply (Set.ext_iff.mp unbounded_orders _).mpr
  rintro ⟨u,hu⟩
  obtain ⟨v,hv⟩ := exists_gt (max u 0)
  have he := inv_transfer h.irrational (by linarith [(le_max_right u 0).trans_lt hv] : 0 < v+1)
    (order_of_liouville h _)
  exact ((le_max_left u 0).trans_lt hv).not_ge (hu (below_order he (lt_add_one v)))

/-- Multiplying the two approximants gives the image a denominator b*q.den.
The same denominator controls both contributions to the error. -/
theorem blocks_transfer {x y z t K : ℝ} (hy : Irrational y) (ht : 0 < t)
    (hx : t*(1+K) ∈ Orders x) (h : Blocks z t K) (he : z*x = y) : LiouvilleWith t y := by
  refine ⟨|x| + (|z| + 1), frequently_atTop.mpr ?_⟩
  intro n
  have hp := tendsto_natCast_atTop_atTop.eventually h
  obtain ⟨b,⟨m,_,hm⟩,⟨q,hq,hq'⟩,hb⟩ :=
    (Frequently.and_eventually hx (hp.and (eventually_ge_atTop (max n 1)))).exists
  have hb₁ : 1 ≤ (b : ℝ) := by exact_mod_cast (le_max_right n 1).trans hb
  have hb' := zero_lt_one.trans_le hb₁
  have hq₁ := Back.den q
  have hq₂ := zero_lt_one.trans_le hq₁
  have h₀ : ((b : ℝ)*q.den)^t ≤ (b : ℝ)^(t*(1+K)) := by
    rw [mul_comm t, Real.rpow_mul hb'.le, Real.rpow_add hb', Real.rpow_one]
    exact Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hq hb'.le) ht.le
  have h₁ : 1 ≤ ((b : ℝ)*q.den)^t :=
    Real.one_le_rpow (one_le_mul_of_one_le_of_one_le hb₁ hq₁) ht.le
  have h₂ : |(q : ℝ)| ≤ |z| + 1 := by
    have hl := hq'.trans (one_div_le_one_div_of_le zero_lt_one h₁)
    rw [one_div_one] at hl
    linarith only [hl, abs_sub_abs_le_abs_sub (q : ℝ) z, abs_sub_comm (q : ℝ) z]
  have h₃ := hm.trans_le (one_div_le_one_div_of_le (by positivity) h₀)
  let c := m*q.num
  refine ⟨b*q.den, ((le_max_left n 1).trans hb).trans
    (Nat.le_mul_of_pos_right _ q.den_pos), c, ?_, ?_⟩
  · simpa only [Int.cast_natCast] using hy.ne_rational c (↑(b*q.den))
  have hid : y - (c : ℝ) / (↑(b*q.den) : ℝ) =
      x*(z - (q : ℝ)) + (q : ℝ)*(x - (m : ℝ)/b) := by
    rw [← he, Back.rep]
    unfold c
    push_cast
    rw [← div_mul_div_comm]
    ring
  rw [hid, Nat.cast_mul, add_div]
  apply (abs_add_le _ _).trans_lt
  rw [abs_mul, abs_mul]
  apply add_lt_add_of_le_of_lt
  · simpa only [← mul_div_assoc, mul_one] using
      mul_le_mul_of_nonneg_left hq' (abs_nonneg x)
  · apply (mul_le_mul_of_nonneg_right h₂ (abs_nonneg _)).trans_lt
    simpa only [← mul_div_assoc, mul_one] using
      mul_lt_mul_of_pos_left h₃ (by positivity : 0 < |z| + 1)

theorem blocks_exclude {x y z r t K : ℝ} (hr : 2 ≤ r) (ht : r < t) (hy : y ∈ Low r)
    (hx : t*(1+K) ∈ Orders x) (h : Blocks z t K) (he : z*x = y) : False := by
  obtain ⟨u,hu,hy'⟩ := hy
  obtain ⟨v,hv,hv'⟩ := exists_between ht
  have hg := blocks_transfer hy'.1 (by linarith : 0 < t) hx h he
  exact hv.not_ge ((hy'.2.1 (below_order hg hv')).trans hu)

theorem blocks_mixed {r s : ℝ} (hr : 2 ≤ r) :
    Obstruction r s ⊆ (Low r * High s)ᶜ := by
  rintro z ⟨t,K,ht,hk,hs,h⟩ he
  obtain ⟨y,hy,x,hx,hxy⟩ := Set.mem_mul.mp he
  have h₀ : 2 ≤ s := by nlinarith
  have hi : Irrational x ∧ t*(1+K) ∈ Orders x⁻¹ := by
    rcases hx with ⟨u,hu,hx⟩|hx
    · exact ⟨hx.1, order_of_exact (inv_order (h₀.trans hu) hx) (hs.trans_le hu)⟩
    · exact ⟨hx.irrational, order_of_liouville (inv_liouville hx) _⟩
  exact blocks_exclude hr ht hy hi.2 h (by rw [← hxy, mul_inv_cancel_right₀ hi.1.ne_zero])

theorem blocks_mixed_inf {r : ℝ} (hr : 2 ≤ r) :
    ObstructionInf r ⊆ (Low r * {x | Liouville x})ᶜ := by
  rintro z ⟨t,K,ht,_,h⟩ he
  obtain ⟨y,hy,x,hx,hxy⟩ := Set.mem_mul.mp he
  have hi := inv_liouville hx
  exact blocks_exclude hr ht hy (order_of_liouville hi _) h
    (by rw [← hxy, mul_inv_cancel_right₀ (Liouville.irrational hx).ne_zero])

end Sumsets.MulGrid
