module

public import SumsetQuestion
public import Farey

/-! Count distinct rational centres by their spacing, allowing nonreduced
representatives. A group of comparable denominators makes one cover. -/

public section
noncomputable section
open Set
namespace Sumsets.Cover

@[expose] def Centres (a R L : ℝ) : Set ℝ :=
  {x | |x-a| ≤ 2/R ∧ ∃ (p : ℤ) (q : ℕ), 0 < q ∧ (q : ℝ) ≤ L ∧ x = (p : ℝ)/q}

theorem gap {p r : ℤ} {q s : ℕ} (hq : (0 : ℝ) < q) (hs : (0 : ℝ) < s)
    (h : (p : ℝ) / q ≠ (r : ℝ) / s) :
    1 / ((q : ℝ)*s) ≤ |(p : ℝ)/q - (r : ℝ)/s| := by
  have hn : (p : ℝ) * s ≠ (r : ℝ) * q :=
    fun he => h ((div_eq_div_iff hq.ne' hs.ne').mpr he)
  have ht : p * (s : ℤ) ≠ r * (q : ℤ) := by exact_mod_cast hn
  have he : (1 : ℝ) ≤ |(p : ℝ) * s - (r : ℝ) * q| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr ht)
  rw [div_sub_div _ _ hq.ne' hs.ne', abs_div, abs_of_pos (mul_pos hq hs), mul_comm (q : ℝ) r]
  exact div_le_div_of_nonneg_right he (mul_pos hq hs).le

theorem sep {a R L x y : ℝ} (hx : x ∈ Centres a R L) (hy : y ∈ Centres a R L)
    (h : x ≠ y) : 1 ≤ L^2 * |x-y| := by
  obtain ⟨_,p,q,hq,hql,rfl⟩ := hx
  obtain ⟨_,r,s,hs,hsl,rfl⟩ := hy
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  refine ((div_le_iff₀' (mul_pos hq' hs')).mp (gap hq' hs' h)).trans ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul hql hsl hs'.le (hq'.le.trans hql)) (abs_nonneg _)

/-- At most 1 + 4L²/R centres in a band of radius 2/R. -/
theorem packing (a : ℝ) {R L : ℝ} (hr : 0 < R) :
    ∃ S : Finset ℝ, ↑S = Centres a R L ∧ (S.card : ℝ) ≤ 1 + 4*L^2/R := by
  let f (x : ℝ) := L^2 * (x-a+2/R)
  let g (x : ℝ) := ⌊f x⌋₊
  let B := ⌊4*L^2/R⌋₊
  have lo {x : ℝ} (hx : x ∈ Centres a R L) : 0 ≤ f x :=
    mul_nonneg (sq_nonneg _) (by linarith only [(abs_le.mp hx.1).1])
  have hi : MapsTo g (Centres a R L) (Iic B) := by
    intro x hx
    apply Nat.floor_mono
    have h : x-a+2/R ≤ 4/R := by
      linarith only [(abs_le.mp hx.1).2, show 4/R = 2/R + 2/R by ring]
    exact (mul_le_mul_of_nonneg_left h (sq_nonneg L)).trans_eq (by ring)
  have inj : InjOn g (Centres a R L) := by
    intro x hx y hy he
    by_contra hn
    have hg := sep hx hy hn
    have ht : |f x - f y| < 1 := by
      unfold g at he
      have h₁ := Nat.floor_le (lo hx)
      have h₂ := Nat.lt_floor_add_one (f x)
      rw [he] at h₁ h₂
      exact abs_sub_lt_iff.mpr ⟨by linarith only [h₂,Nat.floor_le (lo hy)],
        by linarith only [h₁,Nat.lt_floor_add_one (f y)]⟩
    rw [show f x - f y = L^2 * (x-y) by unfold f; ring,abs_mul,
      abs_of_nonneg (sq_nonneg _)] at ht
    exact ht.not_ge hg
  have hfin := ((finite_Iic B).subset hi.image_subset).of_finite_image inj
  refine ⟨hfin.toFinset,hfin.coe_toFinset,?_⟩
  have he : (↑(Finset.Iic B) : Set ℕ) = Iic B := by ext; simp
  have hm := Finset.card_le_card_of_injOn (s := hfin.toFinset) (t := Finset.Iic B) g
    (by rw [hfin.coe_toFinset,he]; exact hi) (by rw [hfin.coe_toFinset]; exact inj)
  rw [Nat.card_Iic] at hm
  apply (Nat.cast_le.mpr hm).trans
  push_cast
  rw [add_comm]
  exact add_le_add le_rfl (Nat.floor_le (by positivity))

/-- Points of a fixed window class in the current interval. -/
@[expose] def Cell (w θ C X a : ℝ) : Set ℝ :=
  {z | Scales z w θ C ∧ |z-a| ≤ 1/X^w}

/-- Y is the lower end of a denominator bin of ratio B. -/
@[expose] def group (w θ C X a B Y : ℝ) : Set ℝ :=
  if Y ≤ C*(B*X)^θ then ⋃ v ∈ Centres a (X^w) (B*Y), Cell w θ C Y v else ∅

theorem cover {w θ C X a B : ℝ} (hw : 0 < w) (hx : 1 ≤ X) (hb : 1 < B) :
    Cell w θ C X a ⊆ ⋃ j : ℕ, group w θ C X a B (B^(j+1)*X) := by
  intro z hz
  have hx' := zero_lt_one.trans_le hx
  have hb' := zero_lt_one.trans hb
  obtain ⟨q,hq,hc,p,hp⟩ := hz.1 (B*X) (one_le_mul_of_one_le_of_one_le hb.le hx)
  obtain ⟨j,h₁,h₂⟩ := exists_nat_pow_near ((one_le_div (by positivity)).mpr hq.le) hb
  let Y := B^(j+1)*X
  have hl : Y ≤ q := by
    unfold Y
    rw [pow_succ, mul_assoc]
    exact (le_div_iff₀ (by positivity)).mp h₁
  have hu : (q : ℝ) ≤ B*Y := by
    apply ((div_lt_iff₀ (by positivity)).mp h₂).le.trans_eq
    unfold Y
    ring
  have hy : X ≤ Y := le_mul_of_one_le_left hx'.le (one_le_pow₀ hb.le)
  have hy' := hx'.trans_le hy
  have he := hp.trans (one_div_le_one_div_of_le (by positivity) (Real.rpow_le_rpow hy'.le hl hw.le))
  have ht := he.trans (one_div_le_one_div_of_le (by positivity) (Real.rpow_le_rpow hx'.le hy hw.le))
  apply mem_iUnion.mpr
  refine ⟨j, ?_⟩
  change z ∈ group w θ C X a B Y
  rw [group,ite_eq_left (hl.trans hc)]
  refine mem_iUnion.mpr ⟨(p : ℝ)/q, mem_iUnion.mpr ⟨⟨?_,p,q,?_,hu,rfl⟩,hz.1,he⟩⟩
  · rw [abs_sub_comm] at ht
    linarith only [abs_sub_le ((p : ℝ)/q) z a,hz.2,ht,
      show 2/X^w = 1/X^w + 1/X^w by ring]
  · exact_mod_cast (hy'.trans_le hl)

end Sumsets.Cover
