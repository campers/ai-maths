module

public import LinkMaximum

/-! Cover by countably many ranges of irrationality exponents.
The bounds below require only the indicated approximations to the sum. -/

public section
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology ENNReal NNReal MeasureTheory
namespace Sumsets.Back

variable {r s a U m v V : ℝ}

theorem lower_pos (hr : 2 ≤ r) (hs : r*(r+1) < s) : 0 < Lower r s := by
  let a := (s-r)/r^2
  have ha : 1 < a := (adata hr hs rfl).1
  have hm := maximum hr hs rfl (le_refl (start r a))
  have hβ := (beta_range hr ha (le_refl (start r a))).1
  exact pos_of_mul_pos_left (zero_lt_one.trans_le (hβ.trans hm)) (by linarith [start_gt hr ha])

theorem bracket (hr : 2 ≤ r) (hs : r*(r+1) < s) (he : a = (s-r)/r^2)
    (hm : start r a ≤ m) (hu : Lower r s < U) :
    ∃ p q : ℚ, 2 < (p : ℝ) ∧ (p : ℝ) < m ∧ m < q ∧ β r a q < U*p := by
  have ha := (adata hr hs he).1
  have hm' := (start_gt hr ha).trans_le hm
  have hU := (lower_pos hr hs).trans hu
  have hc : β r a m / U < m := by
    rw [div_lt_iff₀ hU,mul_comm]
    exact (maximum hr hs he hm).trans_lt (mul_lt_mul_of_pos_right hu (by linarith))
  obtain ⟨p,hp,hpm⟩ := exists_rat_btwn (max_lt (hr.trans_lt hm') hc)
  obtain ⟨h₂,hp'⟩ := max_lt_iff.mp hp
  rw [div_lt_iff₀ hU,mul_comm] at hp'
  have ht : ContinuousAt (β r a) m :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (denom hr ha hm).ne'
  have hh := ht.eventually_lt (continuousAt_const (y := U*(p : ℝ))) hp'
  obtain ⟨t,ht',hs'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (eventually_nhdsWithin_of_eventually_nhds (s := Ioi m) hh)
  obtain ⟨q,hq,hqt⟩ := exists_rat_btwn (show m < t from ht')
  exact ⟨p,q,h₂,hpm,hq,hs' ⟨hq,hqt⟩⟩

def Slice (r a v V : ℝ) : Set ℝ :=
  {z | Irrational z ∧ Linked z r (1/a) ∧ v ∈ RationalOrders z ∧ V ∉ RationalOrders z}

theorem slice_dim (hr : 2 ≤ r) (ha : 1 < a) (hv : 2 < v)
    (hV : start r a ≤ V) (h : β r a V < U*v) :
    dimH (Slice r a v V) ≤ ENNReal.ofReal U := by
  have hp : 0 < a := by linarith
  have hd := one_div_pos.mpr hp
  have hV' := (start_gt hr ha).trans_le hV
  obtain ⟨α,hα,hu⟩ := exists_between (lt_min (beta_range hr ha hV).2 h)
  have hv' : 0 < v := by linarith
  let δ := 1/a/(V-r)
  let Z (n : ℕ) := {z : ℝ | |z| ≤ n+1 ∧
    ∀ X : ℝ, n+1 ≤ X → ∃ b, Link z r (1/a) X b ∧ X^δ ≤ (b.den : ℝ)}
  apply dim_by (fun n : ℕ => {z ∈ Z n | v ∈ RationalOrders z})
  · rintro z ⟨hz,hl,ho,hno⟩
    obtain ⟨M,hM⟩ := eventually_atTop.1
      ((show ∀ᶠ X in atTop, ∃ b, Link z r (1/a) X b from hl).and
        (scale_floor (by linarith) hd hz hV' hno))
    obtain ⟨n,hn⟩ := exists_nat_gt (max |z| M)
    obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hn
    refine ⟨n,⟨by linarith,fun X hx => ?_⟩,ho⟩
    obtain ⟨⟨b,hb⟩,hh⟩ := hM X (by linarith)
    exact ⟨b,hb,hh b hb⟩
  · intro n
    obtain ⟨C,hc,hb⟩ := band_bound hr hd (lt_min_iff.mp hu).1.le (recursion hr ha hV hα)
      (show 1 ≤ (n:ℝ)+1 by simp) (Z := Z n) (fun _ hz => hz.1) (fun _ hx _ hz => hz.2 _ hx)
    exact (band_dim hv hc.le hb).trans (ENNReal.ofReal_le_ofReal
      ((div_le_iff₀ hv').mpr (lt_min_iff.mp hu).2.le))

theorem regular (hr : 2 ≤ r) (hs : r*(r+1) < s) (he : a = (s-r)/r^2)
    (hu : Lower r s < U) :
    dimH {z | Irrational z ∧ Linked z r (1/a) ∧ BddAbove (RationalOrders z)} ≤
      ENNReal.ofReal U := by
  have ha := (adata hr hs he).1
  let I := {i : ℚ × ℚ // 2 < (i.1 : ℝ) ∧ start r a ≤ (i.2 : ℝ) ∧ β r a i.2 < U*i.1}
  apply dim_by (fun i : I => Slice r a i.val.1 i.val.2)
  · rintro z ⟨hz,hl,hb⟩
    have ho := linked_order (by linarith) (one_div_pos.mpr (by linarith)) hz hl
    have hm := isLUB_csSup ⟨_,ho⟩ hb
    have h₀ := start_le hr ha hz hl hm
    obtain ⟨p,q,hp,hp',hq,hpq⟩ := bracket hr hs he h₀ hu
    refine ⟨⟨⟨p,q⟩,hp,h₀.trans hq.le,hpq⟩,hz,hl,?_,fun h => hq.not_ge (hm.1 h)⟩
    obtain ⟨t,ht,hpt,_⟩ := hm.exists_between hp'
    have hh : 0 < (p : ℝ) := by linarith
    exact infinite_of_order hh (order_of_infinite (hh.trans hpt) ht hpt)
  · intro i
    exact slice_dim hr ha i.property.1 i.property.2.1 i.property.2.2

theorem limit_dim {Z : Set ℝ} {D : ℝ} (hp : 0 ≤ D)
    (h : ∀ U : ℝ, D < U → dimH Z ≤ ENNReal.ofReal U) :
    dimH Z ≤ ENNReal.ofReal D := by
  apply dimH_le
  intro d hd
  by_contra! hh
  have hg : D < (d : ℝ) := (ENNReal.ofReal_le_coe.mp hh.le).lt_of_ne
    (by intro he; rw [he,ENNReal.ofReal_coe_nnreal] at hh; exact hh.false)
  obtain ⟨U,hu,hud⟩ := exists_between hg
  have hm : dimH Z < d := by
    apply (h U hu).trans_lt
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_lt_ofReal_iff (hp.trans_lt hg) |>.mpr hud
  exact ENNReal.zero_ne_top ((hausdorffMeasure_of_dimH_lt hm).symm.trans hd)

theorem exceptional_zero :
    dimH {z : ℝ | ¬Irrational z ∨ ¬ BddAbove (RationalOrders z)} = 0 := by
  have hq : dimH {z | ¬Irrational z} = 0 := by
    apply dimH_countable
    apply (countable_range (fun q : ℚ => (q : ℝ))).mono
    exact fun _ hz => not_not.mp hz
  have hi : dimH {z | ¬BddAbove (RationalOrders z)} ≤ ENNReal.ofReal 0 := by
    apply limit_dim le_rfl
    intro U hu
    obtain ⟨v,hv⟩ := exists_gt (max 2 (2/U))
    obtain ⟨hv',hm⟩ := max_lt_iff.mp hv
    apply le_trans _ ((high_dim hv').trans (ENNReal.ofReal_le_ofReal ?_))
    · apply dimH_mono
      intro z hz
      obtain ⟨t,ht,hh⟩ := not_bddAbove_iff.mp hz v
      have hp : 0 < v := by linarith
      exact infinite_of_order hp (order_of_infinite (hp.trans hh) ht hh)
    · rw [div_le_iff₀ (by linarith : 0 < v),mul_comm]
      exact ((div_lt_iff₀ hu).mp hm).le
  rw [ENNReal.ofReal_zero] at hi
  rw [ofPred_or,dimH_union,hq]
  exact le_antisymm (max_le le_rfl hi) bot_le

theorem linked_dim (hr : 2 ≤ r) (hs : r*(r+1) < s) (he : a = (s-r)/r^2) :
    dimH {z | Linked z r (1/a)} ≤ ENNReal.ofReal (Lower r s) := by
  have h := limit_dim (lower_pos hr hs).le (fun _ hu => regular hr hs he hu)
  have hj : {z | Linked z r (1/a)} ⊆
      {z | ¬Irrational z ∨ ¬ BddAbove (RationalOrders z)} ∪
      {z | Irrational z ∧ Linked z r (1/a) ∧ BddAbove (RationalOrders z)} := by
    intro z hz
    by_cases hi : Irrational z
    · by_cases hb : BddAbove (RationalOrders z)
      · exact Or.inr ⟨hi,hz,hb⟩
      exact Or.inl (Or.inr hb)
    exact Or.inl (Or.inl hi)
  apply (dimH_mono hj).trans
  rw [dimH_union,exceptional_zero]
  exact max_le bot_le h

end Sumsets.Back
