module

public import LinkOrders

/-! Optimising the upper bound from the denominator count. -/

public section
noncomputable section
open Set
namespace Sumsets.Back

@[expose] def β (r a V : ℝ) : ℝ := (2*(a*(V-r))-V)/(a*(V-r)-1)

variable {r a s V α : ℝ}

theorem adata (hr : 2 ≤ r) (hs : r*(r+1) < s) (he : a = (s-r)/r^2) :
    1 < a ∧ a*r^2 = s-r := by
  have hp : 0 < r := by linarith
  rw [he]
  exact ⟨(lt_div_iff₀ (by positivity)).mpr (by nlinarith),div_mul_cancel₀ _ (by positivity)⟩

theorem denom (hr : 2 ≤ r) (ha : 1 < a) (hv : start r a ≤ V) :
    0 < a*(V-r)-1 := by
  have h := (div_le_iff₀ (sub_pos.mpr ha)).mp hv
  linarith [start_gt hr ha]

theorem beta_range (hr : 2 ≤ r) (ha : 1 < a) (hv : start r a ≤ V) :
    1 ≤ β r a V ∧ β r a V < 2 := by
  have hp := denom hr ha hv
  have h := (div_le_iff₀ (sub_pos.mpr ha)).mp hv
  rw [β,le_div_iff₀ hp,div_lt_iff₀ hp]
  constructor <;> linarith [start_gt hr ha]

theorem recursion (hr : 2 ≤ r) (ha : 1 < a) (hv : start r a ≤ V) (h : β r a V < α) :
    2-1/a+1/a/(V-r)*(α-r) < α := by
  have h₁ : 0 < a := by linarith
  have h₂ := sub_pos.mpr ((start_gt hr ha).trans_le hv)
  rw [β,div_lt_iff₀ (denom hr ha hv)] at h
  field_simp
  linarith only [h]

theorem lower_left (hr : 2 ≤ r) (hs : r*(r+1) < s) (hu : s ≤ 2*r^2)
    (he : a = (s-r)/r^2) : Lower r s = 1/start r a ∧ 2*r ≤ start r a := by
  obtain ⟨ha,he'⟩ := adata hr hs he
  have hp : 0 < r := by linarith
  have ha' := sub_pos.mpr ha
  have hv := start_gt hr ha
  have h₁ : 0 < a*r-1 := by nlinarith
  have h₂ : 0 < s-2*r := by nlinarith
  rw [Lower,ite_eq_left hu]
  constructor
  · rw [start,div_div_eq_mul_div,one_mul,div_eq_div_iff (mul_pos hp h₂).ne' h₁.ne']
    linear_combination -(r-1)*he'
  · apply (le_div_iff₀ ha').mpr
    apply le_of_mul_le_mul_right _ hp
    linarith only [hu,he']

theorem left_max (hr : 2 ≤ r) (ha : 1 < a) (hv : start r a ≤ V)
    (hl : 2*r ≤ start r a) : β r a V ≤ (1/start r a)*V := by
  have hpos : 0 < start r a := by linarith [start_gt hr ha]
  have h := (div_eq_iff (sub_pos.mpr ha).ne').mp
    (show (a*r-1)/(a-1) = start r a from rfl)
  have he : V*(a*(V-r)-1)-(2*(a*(V-r))-V)*start r a =
      a*(V-start r a)*(V-2*r) := by
    linear_combination V*h
  rw [β,div_le_iff₀ (denom hr ha hv),div_mul_eq_mul_div,div_mul_eq_mul_div,
    le_div_iff₀ hpos]
  have hp := mul_nonneg (mul_nonneg (by linarith : 0 ≤ a) (sub_nonneg.mpr hv))
    (sub_nonneg.mpr (hl.trans hv))
  linarith only [he,hp]

theorem right_max (hr : 2 ≤ r) (ha : 1 < a) (hv : start r a ≤ V) :
    β r a V ≤ ((a*Real.sqrt (2*r)-Real.sqrt (a*(r-2)+1))/(a*r+1))^2*V := by
  let m := Real.sqrt (2*r)
  let n := Real.sqrt (a*(r-2)+1)
  let h := (a*m-n)/(a*r+1)
  have hm : m^2 = 2*r := Real.sq_sqrt (by linarith)
  have hn : n^2 = a*(r-2)+1 := Real.sq_sqrt (by nlinarith)
  have hp : 0 < a*r+1 := by nlinarith
  have hq : h^2*(a*r+1)-2*a*m*h+(2*a-1) = 0 := by
    unfold h
    field_simp
    linear_combination -a^2*hm + hn
  have he : h^2*V*(a*(V-r)-1)-(2*(a*(V-r))-V) = a*(h*V-m)^2 := by
    linear_combination -V*hq - a*hm
  rw [β,div_le_iff₀ (denom hr ha hv)]
  exact sub_nonneg.mp (he.trans_ge (mul_nonneg (by linarith) (sq_nonneg _)))

theorem maximum (hr : 2 ≤ r) (hs : r*(r+1) < s) (he : a = (s-r)/r^2)
    (hv : start r a ≤ V) : β r a V ≤ Lower r s * V := by
  have ha := (adata hr hs he).1
  rcases le_or_gt s (2*r^2) with hh|hh
  · obtain ⟨he',hl⟩ := lower_left hr hs hh he
    rw [he']
    exact left_max hr ha hv hl
  rw [Lower,ite_eq_right (not_le.mpr hh),← he]
  exact right_max hr ha hv

end Sumsets.Back
