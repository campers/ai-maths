module

public import BandCost

/-! The minimum possible finite order of an irrational with a link at every scale. -/

public section
noncomputable section
open Filter Set
open scoped Topology
namespace Sumsets.Back

variable {r d V z X : ℝ} {b q : ℚ}

theorem link_error (hr : 0 ≤ r) (hx : 0 < X) (h : Link z r d X b) :
    |z-(b : ℝ)| ≤ 1/X^d :=
  h.2.trans (one_div_le_one_div_of_le (by positivity)
    (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (den b) hr)))

theorem escape (hr : 0 ≤ r) (hd : 0 < d) (hz : Irrational z) {S : Set ℚ} (hs : S.Finite) :
    ∀ᶠ X : ℝ in atTop, ∀ b : ℚ, Link z r d X b → b ∉ S := by
  have ht := (tendsto_rpow_atTop hd).const_div_atTop 1
  have he : ∀ᶠ X : ℝ in atTop, ∀ b ∈ S, 1/X^d < |z-(b : ℝ)| := by
    apply hs.eventually_all.mpr
    exact fun b _ => ht.eventually (eventually_lt_nhds (abs_pos.mpr
      (sub_ne_zero.mpr (hz.ne_rat b))))
  filter_upwards [he,eventually_gt_atTop 0] with X hx hp b hb h
  exact (hx b h).not_ge (link_error hr hp hb)

theorem large (hr : 0 ≤ r) (hd : 0 < d) (hz : Irrational z) (M : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ b : ℚ, Link z r d X b → M < b.den := by
  obtain ⟨n,hn⟩ := exists_nat_gt M
  filter_upwards [escape hr hd hz (finite_near z n),eventually_ge_atTop 1]
    with X he hx b hb
  by_contra! hm
  have hb' := link_error hr (zero_lt_one.trans_le hx) hb
  exact he b hb ⟨hb'.trans (div_le_self zero_le_one (Real.one_le_rpow hx hd.le)),
    by exact_mod_cast hm.trans hn.le⟩

theorem linked_order (hr : 0 ≤ r) (hd : 0 < d) (hz : Irrational z) (h : Linked z r d) :
    r ∈ RationalOrders z := by
  intro he
  obtain ⟨X,⟨b,hb⟩,h₁,h₂⟩ := ((show ∀ᶠ X in atTop, ∃ b, Link z r d X b from h).and
    ((escape hr hd hz he).and (eventually_ge_atTop 1))).exists
  apply h₁ b hb
  have hp := pos b
  exact hb.2.trans (one_div_le_one_div_of_le (by positivity)
    (le_mul_of_one_le_left (by positivity) (Real.one_le_rpow h₂ hd.le)))

theorem scale_floor (hr : 0 ≤ r) (hd : 0 < d) (hz : Irrational z) (hv : r < V)
    (ho : V ∉ RationalOrders z) :
    ∀ᶠ X : ℝ in atTop, ∀ b, Link z r d X b → X^(d/(V-r)) ≤ (b.den : ℝ) := by
  have hf : {q : ℚ | |z-(q : ℝ)| ≤ 1/(q.den : ℝ)^V}.Finite := not_not.mp ho
  filter_upwards [escape hr hd hz hf,eventually_gt_atTop 0] with X he hx b hb
  have hb' := pos b
  have h₁ : 1/(b.den : ℝ)^V < |z-(b : ℝ)| := not_le.mp (he b hb)
  have h₂ := (one_div_lt_one_div (by positivity) (by positivity)).mp (h₁.trans_le hb.2)
  rw [← Real.rpow_le_rpow_iff (by positivity) hb'.le (sub_pos.mpr hv),
    ← Real.rpow_mul hx.le, div_mul_cancel₀ _ (sub_pos.mpr hv).ne',
    Real.rpow_sub hb',le_div_iff₀ (by positivity)]
  exact h₂.le

theorem balanced (hr : 2 ≤ r) (hd : 0 < d) (hz : Irrational z) (h : Linked z r d) :
    ∃ᶠ X : ℝ in atTop, ∃ b, Link z r d X b ∧ (b.den : ℝ)^(r-1) ≤ 2*X^(1-d) := by
  apply frequently_atTop.mpr
  intro M
  obtain ⟨L,hL⟩ := eventually_atTop.1 h
  have hr' : 0 ≤ r := by linarith
  obtain ⟨Y,⟨q,hq⟩,h₁,h₂⟩ := ((show ∀ᶠ X in atTop, ∃ b, Link z r d X b from h).and
    ((large hr' hd hz (max M L)).and
      ((tendsto_rpow_atTop hd).eventually (eventually_ge_atTop 4)))).exists
  obtain ⟨hm,hl⟩ := max_lt_iff.mp (h₁ q hq)
  obtain ⟨b,hb⟩ := hL _ hl.le
  refine ⟨q.den,hm.le,b,hb,?_⟩
  have he := (parent hb le_rfl (close h₂ hr hq)).1.trans hb.2
  have hp := pos b
  have hp' := pos q
  rw [Real.rpow_sub hp,Real.rpow_one,Real.rpow_sub hp',Real.rpow_one]
  field_simp at he ⊢
  linarith only [he]

theorem subcritical (hr : 2 ≤ r) (hd : 1 ≤ d) (h : Linked z r d) : ¬ Irrational z := by
  intro hz
  have hp : 0 < d := by linarith
  obtain ⟨X,⟨b,hb,he⟩,hh,hx⟩ := ((balanced hr hp hz h).and_eventually
    ((large (by linarith : 0 ≤ r) hp hz 2).and (eventually_ge_atTop 1))).exists
  have hh' := Real.rpow_le_rpow_of_exponent_le (den b) (by linarith : 1 ≤ r-1)
  rw [Real.rpow_one] at hh'
  linarith only [hh b hb,hh',he,Real.rpow_le_one_of_one_le_of_nonpos hx
    (by linarith : 1-d ≤ 0)]

theorem bound_order (hr : 2 ≤ r) (hd : 0 < d) (hz : Irrational z) (h : Linked z r d)
    (hv : r < V) (ho : V ∉ RationalOrders z) :
    d*(r-1) ≤ (1-d)*(V-r) := by
  have he : d/(V-r)*(r-1) ≤ 1-d := by
    by_contra! hg
    have ht := (tendsto_rpow_atTop (sub_pos.mpr hg)).eventually (eventually_gt_atTop 2)
    obtain ⟨X,⟨b,hb,hb'⟩,hh,hx,hg'⟩ := ((balanced hr hd hz h).and_eventually
      ((scale_floor (by linarith) hd hz hv ho).and ((eventually_gt_atTop 0).and ht))).exists
    have hm := (Real.rpow_le_rpow (by positivity) (hh b hb) (by linarith : 0 ≤ r-1)).trans hb'
    rw [← Real.rpow_mul hx.le] at hm
    exact hg'.not_ge (by rwa [Real.rpow_sub hx _ (1-d),div_le_iff₀ (by positivity)])
  rwa [div_mul_eq_mul_div,div_le_iff₀ (sub_pos.mpr hv)] at he

@[expose] def start (r a : ℝ) : ℝ := (a*r-1)/(a-1)

theorem start_gt {a : ℝ} (hr : 2 ≤ r) (ha : 1 < a) : r < start r a :=
  (lt_div_iff₀ (sub_pos.mpr ha)).mpr (by linarith)

theorem start_le {a m : ℝ} (hr : 2 ≤ r) (ha : 1 < a) (hz : Irrational z)
    (h : Linked z r (1/a)) (hm : IsLUB (RationalOrders z) m) : start r a ≤ m := by
  have hp : 0 < a := by linarith
  have hd := one_div_pos.mpr hp
  have hm' := hm.1 (linked_order (by linarith) hd hz h)
  by_contra! hh
  obtain ⟨V,hV,hv⟩ := exists_between hh
  have he := bound_order hr hd hz h (hm'.trans_lt hV) (fun ht => hV.not_ge (hm.1 ht))
  field_simp at he
  rw [start,lt_div_iff₀ (sub_pos.mpr ha)] at hv
  linarith only [hv,he]

end Sumsets.Back
