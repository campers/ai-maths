module

public import Products

/-! The window construction has exact order on a set of full critical measure. -/

public section
noncomputable section
open Set Filter
open scoped Topology
namespace Sumsets.MulGrid
open Sumsets.Sieve Sumsets.Node

open MeasureTheory MeasureTheory.Measure Sumsets.Back
open scoped ENNReal NNReal MeasureTheory Pointwise
variable {w θ v r s a : ℝ}

theorem primitive_den (n : Node) :
    ∃ b : ℚ, (b:ℝ) = n.x ∧ (b.den:ℝ) = n.Q := by
  let b := Rat.divInt n.p n.q
  have he : (b:ℝ) = n.x := by simp only [b,Rat.cast_divInt,x,Q,Int.cast_natCast]
  have hb := pos b
  have hx : n.p*b.den=b.num*n.q := by
    have h := (div_eq_div_iff n.positive.ne' hb.ne').mp (he.symm.trans (rep b))
    unfold Q at h
    exact_mod_cast h
  have hd : (n.q : ℤ) ∣ (n.a*n.q-n.p*n.b)*b.den := by
    refine ⟨n.a*b.den-b.num*n.b,?_⟩
    linear_combination -n.b*hx
  have hd' : n.q ∣ b.den := by
    rw [← Int.natCast_dvd_natCast]
    rcases (abs_eq (by norm_num : (0:ℤ) ≤ 1)).mp n.det with h | h <;> simpa [h] using hd
  have hd'' : b.den ∣ n.q := Int.natCast_dvd_natCast.mp (Rat.den_dvd n.p n.q)
  exact ⟨b,he,by unfold Q;exact_mod_cast Nat.dvd_antisymm hd'' hd'⟩

variable (t : Window)

theorem order_in_body {z : ℝ} (hz : z ∈ t.body root) : t.w ∈ RationalOrders z := by
  apply infinite_of_order t.wpos
  apply frequently_atTop.mpr
  intro N
  obtain ⟨n,h₁,_,h₂⟩ := t.at_scale hz (show (1:ℝ) ≤ N+1 by simp)
  have hp := n.positive
  refine ⟨n.q,?_,n.p,?_,?_⟩
  · exact_mod_cast (show (N:ℝ) ≤ (n.q:ℝ) from le_of_lt ((lt_add_one _).trans h₁))
  · simpa only [Int.cast_natCast] using (t.irrational hz).ne_rational n.p (↑n.q)
  exact h₂.trans_lt (one_div_lt_one_div_of_lt (by positivity)
    (by linarith only [show 0 < n.Q^t.w by positivity]))

theorem window_links {δ : ℝ} (hδ : 0 < δ) (hδ' : δ*t.θ < 1) :
    ∀ᶠ X : ℝ in atTop, ∀ z ∈ t.body root, ∃ b, Link z 2 (δ*(t.w-2)) X b ∧
      X^δ ≤ (b.den:ℝ) := by
  have he := (tendsto_rpow_atTop (sub_pos.mpr hδ')).eventually (eventually_gt_atTop (4096*t.A))
  filter_upwards [he,eventually_ge_atTop 1] with X hX hx z hz
  have hp := zero_lt_one.trans_le hx
  obtain ⟨n,h₁,h₂,h₃⟩ := t.at_scale hz (Real.one_le_rpow hx hδ.le)
  obtain ⟨b,hb,hb'⟩ := primitive_den n
  refine ⟨b,⟨?_,?_⟩,h₁.le.trans_eq hb'.symm⟩
  · rw [hb']
    change 4096*t.A < X^(1-δ*t.θ) at hX
    rw [Real.rpow_sub hp,Real.rpow_one,Real.rpow_mul hp.le,lt_div_iff₀ (by positivity)] at hX
    exact h₂.trans_lt hX
  rw [hb,hb',Real.rpow_mul hp.le]
  have hn := n.positive
  have ht := Real.rpow_le_rpow (by positivity) h₁.le (sub_nonneg.mpr t.order.le)
  apply h₃.trans
  apply one_div_le_one_div_of_le (by positivity)
  apply (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ n.Q^(2:ℝ))).trans
  rw [← Real.rpow_add hn,sub_add_cancel]
  linarith only [show 0 < n.Q^t.w by positivity]

theorem mass_exponent : D t.w t.θ = t.b/t.w := by
  rw [t.D_eq,inv_div]

theorem exceptional_body (hv : t.w < v) :
    μH[D t.w t.θ] {z ∈ t.body root | v ∈ RationalOrders z} = 0 := by
  have hp := t.wpos
  have ht := zero_lt_one.trans t.large
  have hb := t.bpos
  have hw := t.order
  have hv' := hp.trans hv
  have he : t.b < v*(t.b/t.w) := by
    rw [← mul_div_assoc,lt_div_iff₀ hp,mul_comm v]
    exact mul_lt_mul_of_pos_left hv hb
  obtain ⟨α,hα,hα'⟩ := exists_between (lt_min t.high he)
  obtain ⟨ha,ha'⟩ := lt_min_iff.mp hα'
  have hw' := ha.trans hw
  have hgap : (2-α)/(t.w-α) < 1/t.θ := by
    rw [div_lt_div_iff₀ (sub_pos.mpr hw') ht]
    linarith only [t.bal,mul_lt_mul_of_pos_right hα (sub_pos.mpr t.large)]
  obtain ⟨δ,hδ,hδ'⟩ := exists_between hgap
  have hδ₀ := (div_pos (sub_pos.mpr ha) (sub_pos.mpr hw')).trans hδ
  rw [div_lt_iff₀ (sub_pos.mpr hw')] at hδ
  rw [lt_div_iff₀ ht] at hδ'
  obtain ⟨M,hM⟩ := eventually_atTop.1 (window_links t hδ₀ hδ')
  have hZ : ∀ z ∈ t.body root, |z| ≤ max M 2 := by
    intro z hz
    have hh := root.band_iff.mp (t.inside root 0 (mem_iInter.mp hz 0))
    simp [x,root,Q] at hh
    exact le_trans (by linarith only [hh,abs_sub_abs_le_abs_sub z 1,abs_one (α := ℝ)] :
      |z| ≤ 2) (le_max_right _ _)
  have hd := mul_pos hδ₀ (sub_pos.mpr hw)
  have h₁ : 2-δ*(t.w-2)+δ*(α-2) < α := by linarith
  obtain ⟨C,hC,hg⟩ := band_bound le_rfl hd ha.le h₁
    (le_trans (by norm_num : (1:ℝ) ≤ 2) (le_max_right _ _)) hZ
    (fun X hX => hM X ((le_max_left _ _).trans hX))
  let d : ℝ≥0 := ⟨t.b/t.w,by positivity⟩
  rw [mass_exponent,show t.b/t.w = (d:ℝ) from rfl]
  apply hausdorffMeasure_of_dimH_lt (d := d)
  rw [← ENNReal.ofReal_coe_nnreal (p := d)]
  refine (band_dim (hw.trans hv) hC.le hg).trans_lt ?_
  change ENNReal.ofReal (α/v) < ENNReal.ofReal (t.b/t.w)
  rw [ENNReal.ofReal_lt_ofReal_iff (by positivity),div_lt_iff₀ hv',mul_comm]
  exact ha'

/-- Larger exponents cost zero at the window's critical dimension, even when
the allowed denominator gaps exceed the minimal growth rate. -/
theorem window_excess :
    μH[D t.w t.θ] (t.body root \ Exact t.w) = 0 := by
  let I := {q : ℚ // t.w < (q:ℝ)}
  let S (v : I) := {z ∈ t.body root | (v.val:ℝ) ∈ RationalOrders z}
  have hs : t.body root \ Exact t.w ⊆ ⋃ v : I, S v := by
    rintro z ⟨hz,hno⟩
    by_contra hn
    apply hno
    refine ⟨?_,fun _ hu => hu (order_in_body t hz)⟩
    intro v hv
    by_contra! h
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn h
    exact hn (mem_iUnion.mpr ⟨⟨q,hq⟩,hz,infinite_of_order (t.wpos.trans hq)
      (order_of_infinite (t.wpos.trans h) hv hq')⟩)
  exact measure_mono_null hs (measure_iUnion_null fun v => exceptional_body t v.property)

theorem window_full : μH[D t.w t.θ] (t.body root ∩ Exact t.w) = ∞ := by
  have h : μH[D t.w t.θ] (t.body root) = ∞ := by
    rw [t.D_eq];exact t.mass root
  apply top_unique
  rw [← h]
  have hh := measure_union_le (μ := μH[D t.w t.θ])
    (t.body root ∩ Exact t.w) (t.body root \ Exact t.w)
  rw [inter_union_sdiff,window_excess,add_zero] at hh
  exact hh

theorem exact_window (hw : 2 < w) (hθ : w-1 ≤ θ) :
    ∃ C : ℝ, 1 ≤ C ∧ μH[D w θ] (Exact w ∩ {z | Scales z w θ C}) = ∞ := by
  obtain ⟨t,rfl,rfl,_⟩ := Window.existence hw hθ
  refine ⟨_,t.constraint,top_unique ?_⟩
  rw [← window_full t]
  exact measure_mono (fun _ hz => ⟨hz.2,t.scales hz.1⟩)

end Sumsets.MulGrid
