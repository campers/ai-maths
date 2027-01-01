module

public import RationalOrders
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

/-! Matching denominators. This module is independent of the construction. -/

public section
open Filter Set
open scoped Pointwise Topology
namespace Sumsets

theorem below_order {x r t : ℝ} (hx : LiouvilleWith t x) (hr : r < t) : r ∈ Orders x := by
  simpa only [Orders, mem_ofPred_eq, Real.rpow_neg (Nat.cast_nonneg _), one_div] using
    hx.frequently_lt_rpow_neg hr

private theorem matched {q b t w θ C : ℝ} (hb : 0 < b) (hq : 0 < q)
    (ht : 0 < t) (hm : t < w) (hc : 0 < C)
    (hl : b ^ (t / (w-t)) ≤ q) (hu : q ≤ C * (b ^ (t / (w-t))) ^ θ) :
    (q*b)^t ≤ q^w ∧ (q*b)^t ≤ C^t * b^((1 + t / (w-t) * θ) * t) := by
  constructor
  · have h := Real.rpow_le_rpow (by positivity) hl (sub_nonneg.mpr hm.le)
    rw [← Real.rpow_mul hb.le, div_mul_cancel₀ _ (sub_pos.mpr hm).ne'] at h
    rw [Real.mul_rpow hq.le hb.le]
    calc
      _ ≤ q^t * q^(w-t) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = q^w := by rw [← Real.rpow_add hq, add_sub_cancel]
  · rw [Real.rpow_mul hb.le, ← Real.mul_rpow hc.le (by positivity), Real.rpow_add hb,
      Real.rpow_one, Real.rpow_mul hb.le, mul_comm b, ← mul_assoc]
    exact Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right hu hb.le) ht.le

/-- The exponent supplied by the second summand transfers to every order below
t on the first summand. The multiplicative constant is harmless. -/
theorem transfer {y x z t w θ C : ℝ} (hy : Irrational y) (ht : 0 < t) (hm : t < w)
    (hc : 0 < C) (hx : (1 + t / (w-t) * θ) * t ∈ Orders x)
    (hs : Scales z w θ C) (he : y + x = z) : LiouvilleWith t y := by
  refine ⟨1 + C^t, frequently_atTop.mpr ?_⟩
  intro n
  obtain ⟨b,hb,a,_,ha⟩ := frequently_atTop.mp hx (max n 1)
  have h₀ : 1 ≤ (b : ℝ) := by exact_mod_cast le_trans (le_max_right n 1) hb
  have hb' := zero_lt_one.trans_le h₀
  have hT := Real.one_le_rpow h₀ (div_pos ht (sub_pos.mpr hm)).le
  obtain ⟨q,hl,hu,p,hp⟩ := hs _ hT
  have hq' := zero_lt_one.trans (hT.trans_lt hl)
  have hq : 0 < q := by exact_mod_cast hq'
  obtain ⟨h₁,h₂⟩ := matched hb' hq' ht hm hc hl.le hu
  let c : ℤ := p * b - a * q
  refine ⟨q*b, ((le_max_left n 1).trans hb).trans (Nat.le_mul_of_pos_left _ hq), c, ?_, ?_⟩
  · simpa only [Int.cast_natCast] using hy.ne_rational c (↑(q*b))
  have hid : y - (c : ℝ) / (↑(q*b) : ℝ) =
      (z - (p : ℝ) / q) - (x - (a : ℝ) / b) := by
    unfold c
    rw [← he]
    push_cast
    field_simp
    ring
  rw [hid, Nat.cast_mul, add_div]
  apply (abs_sub _ _).trans_lt
  apply add_lt_add_of_le_of_lt (hp.trans (one_div_le_one_div_of_le (by positivity) h₁))
  refine ha.trans_le ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact h₂

private theorem slack {r s w θ : ℝ} (hrw : r < w)
    (h : r * (w-r + θ*r) < (w-r)*s) :
    ∃ t : ℝ, r < t ∧ t < w ∧ (1 + t / (w-t) * θ) * t < s := by
  have h₁ : ∀ᶠ t : ℝ in 𝓝 r, t * (w-t + θ*t) < (w-t)*s :=
    ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) h
  obtain ⟨t,ht,h₂,h₃⟩ := ((eventually_mem_nhdsWithin (a := r) (s := Ioi r)).and
    ((h₁.and (eventually_lt_nhds hrw)).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨t,ht,h₃,?_⟩
  have hd := sub_pos.mpr h₃
  have he : (1 + t / (w-t) * θ) * t = t * (w-t + θ*t) / (w-t) := by
    field_simp
  rw [he, div_lt_iff₀ hd, mul_comm s]
  exact h₂

private theorem exclude {r t w θ C x y z : ℝ} (hr : 2 ≤ r) (hrt : r < t) (ht : t < w)
    (hc : 0 < C) (hy : y ∈ Low r) (hx : (1 + t / (w-t) * θ) * t ∈ Orders x)
    (hs : Scales z w θ C) (he : y + x = z) : False := by
  obtain ⟨r',hr',hy'⟩ := hy
  obtain ⟨l,hl,hl'⟩ := exists_between hrt
  have hg := transfer hy'.1 (by linarith : 0 < t) ht hc hx hs he
  exact hl.not_ge ((hy'.2.1 (below_order hg hl')).trans hr')

theorem matching : Matching := by
  intro F w θ C _ _ hc hF r hr hrw
  have hp := zero_lt_one.trans_le hc
  constructor
  · intro s hs z hz hsum
    obtain ⟨y,hy,x,hx,he⟩ := Set.mem_add.mp hsum
    obtain ⟨t,ht,h₁,h₂⟩ := slack hrw hs
    apply exclude hr ht h₁ hp hy _ (hF z hz) he
    rcases hx with ⟨s',hs',hx⟩|hx
    · exact order_of_exact hx (h₂.trans_le hs')
    · exact order_of_liouville hx _
  · intro z hz hsum
    obtain ⟨y,hy,x,hx,he⟩ := Set.mem_add.mp hsum
    obtain ⟨t,ht,h₁⟩ := exists_between hrw
    exact exclude hr ht h₁ hp hy (order_of_liouville hx _) (hF z hz) he

end Sumsets
