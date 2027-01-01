module

public import SumsetCriterion
public import LinkDimension

/-! Subtraction at a matched scale and the resulting uniform links. -/

public section
noncomputable section
open Set Filter
open scoped Pointwise Topology ENNReal MeasureTheory
namespace Sumsets

variable {r s t K z a : ℝ}

theorem block_transfer {x y : ℝ} (hy : Irrational y) (ht : 0 < t)
    (hx : t*(1+K) ∈ Orders x) (h : Blocks z t K) (he : y+x=z) : LiouvilleWith t y := by
  refine ⟨1+1,frequently_atTop.mpr ?_⟩
  intro n
  have hp := tendsto_natCast_atTop_atTop.eventually h
  obtain ⟨b,⟨m,_,hm⟩,⟨q,hq,hq'⟩,hb⟩ :=
    ((show ∃ᶠ b : ℕ in atTop, ∃ m : ℤ, x ≠ (m : ℝ)/b ∧
      |x-(m : ℝ)/b| < 1/(b : ℝ)^(t*(1+K)) from hx).and_eventually
      (hp.and (eventually_ge_atTop (max n 1)))).exists
  have hb' : 0 < (b : ℝ) := by exact_mod_cast (le_max_right n 1).trans hb
  have hq'' := Back.pos q
  have h₀ : ((b : ℝ)*q.den)^t ≤ (b : ℝ)^(t*(1+K)) := by
    rw [mul_comm t,Real.rpow_mul hb'.le,Real.rpow_add hb',Real.rpow_one]
    exact Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hq hb'.le) ht.le
  let c := q.num * (b : ℤ) - m * q.den
  refine ⟨b*q.den,((le_max_left n 1).trans hb).trans (Nat.le_mul_of_pos_right _ q.den_pos),
    c,?_,?_⟩
  · simpa only [Int.cast_natCast] using hy.ne_rational c (↑(b*q.den))
  have hid : y - (c : ℝ) / (↑(b*q.den) : ℝ) =
      (z - (q : ℝ)) - (x - (m : ℝ) / b) := by
    rw [Back.rep,← he]
    unfold c
    push_cast
    field_simp
    ring
  rw [hid,Nat.cast_mul,add_div]
  exact (abs_sub _ _).trans_lt (add_lt_add_of_le_of_lt hq'
    (hm.trans_le (one_div_le_one_div_of_le (by positivity) h₀)))

theorem block_exclude {x y : ℝ} (hr : 2 ≤ r) (ht : r < t) (hy : y ∈ Low r)
    (hx : t*(1+K) ∈ Orders x) (h : Blocks z t K) (he : y+x=z) : False := by
  obtain ⟨u,hu,hy'⟩ := hy
  obtain ⟨v,hv,hv'⟩ := exists_between ht
  have hg := block_transfer hy'.1 (by linarith : 0 < t) hx h he
  exact hv.not_ge ((hy'.2.1 (below_order hg hv')).trans hu)

theorem blocks_mixed (hr : 2 ≤ r) : Obstruction r s ⊆ (Low r + High s)ᶜ := by
  rintro z ⟨t,K,ht,_,hs,h⟩ he
  obtain ⟨y,hy,x,hx,hxy⟩ := Set.mem_add.mp he
  refine block_exclude hr ht hy ?_ h hxy
  rcases hx with ⟨u,hu,hx⟩|hx
  · exact order_of_exact hx (hs.trans_le hu)
  · exact order_of_liouville hx _

theorem blocks_mixed_inf (hr : 2 ≤ r) :
    ObstructionInf r ⊆ (Low r + {x | Liouville x})ᶜ := by
  rintro z ⟨t,K,ht,_,h⟩ he
  obtain ⟨y,hy,x,hx,hxy⟩ := Set.mem_add.mp he
  exact block_exclude hr ht hy (order_of_liouville hx _) h hxy

theorem block_link {d : ℝ} (ht : r ≤ t) (ht' : 0 < t)
    (hd : 0 < d) (hk : d*K < t) (h : Blocks z t K) : Back.Linked z r d := by
  have hp := div_pos hd ht'
  filter_upwards [(tendsto_rpow_atTop hp).eventually h,eventually_gt_atTop 1]
    with X hh hx
  have hx' : 0 < X := by linarith
  obtain ⟨b,hb,he⟩ := hh
  refine ⟨b,hb.trans_lt ?_,he.trans (one_div_le_one_div_of_le (by positivity) ?_)⟩
  · rw [← Real.rpow_mul hx'.le]
    exact Real.rpow_lt_self_of_one_lt hx (by rwa [div_mul_eq_mul_div,div_lt_one ht'])
  · rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul hx'.le,
      div_mul_cancel₀ _ ht'.ne']
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (Back.den b) ht)
      (by positivity)

theorem obstruction_link (hr : 2 ≤ r) (hs : r < s) (ha : a = (s-r)/r^2)
    (h : z ∈ Obstruction r s) : Back.Linked z r (1/a) := by
  obtain ⟨t,K,ht,hk,hu,h⟩ := h
  have hp : 0 < r := by linarith
  have h₁ : 0 < a := ha.symm ▸ div_pos (sub_pos.mpr hs) (by positivity)
  apply block_link ht.le (hp.trans ht) (one_div_pos.mpr h₁) _ h
  have he : a*r^2 = s-r := ha.symm ▸ div_mul_cancel₀ _ (by positivity)
  rw [div_mul_eq_mul_div,div_lt_iff₀ h₁,one_mul]
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith only [he,hu,ht,mul_lt_mul_of_pos_right ht hk,
    mul_lt_mul_of_pos_right ht (mul_pos hp h₁)]

theorem obstruction_equal (hr : 2 ≤ r) : Obstruction r r = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro z ⟨t,K,ht,hk,he,_⟩
  nlinarith

theorem obstruction_low (hr : 2 ≤ r) (hs : r < s) (hu : s ≤ r*(r+1)) :
    Obstruction r s = {z | ¬ Irrational z} := by
  ext z
  constructor
  · intro h
    have hp : 0 < r := by linarith
    have he : 1 ≤ 1/((s-r)/r^2) := by
      rw [one_div_div,le_div_iff₀ (sub_pos.mpr hs)]
      nlinarith
    exact Back.subcritical hr he (obstruction_link hr hs rfl h)
  · intro h
    obtain ⟨q,hq⟩ : ∃ q : ℚ, (q : ℝ) = z := not_not.mp h
    obtain ⟨t,ht,h₁⟩ := exists_between hs
    have hp : 0 < t := by linarith
    obtain ⟨K,hk,h₂⟩ := exists_between (sub_pos.mpr ((one_lt_div hp).mpr h₁))
    refine ⟨t,K,ht,hk,?_,?_⟩
    · rw [mul_comm,← lt_div_iff₀ hp]
      linarith
    filter_upwards [(tendsto_rpow_atTop hk).eventually (eventually_ge_atTop (q.den : ℝ)),
      eventually_gt_atTop 0] with P hd hP
    exact ⟨q,hd,by rw [hq,sub_self,abs_zero]; positivity⟩

theorem obstruction_dim (hr : 2 ≤ r) (hs : r*(r+1) < s) :
    dimH (Obstruction r s) ≤ ENNReal.ofReal (Lower r s) :=
  (dimH_mono (fun _ h => obstruction_link hr (by nlinarith : r < s) rfl h)).trans
    (Back.linked_dim hr hs rfl)

end Sumsets
