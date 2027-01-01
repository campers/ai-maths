module

public import RationalPivot

/-! Normalize each inequality by the absolute value of its first nonzero coefficient. -/

@[expose] public section
namespace Sumsets.Spectra.Decide

namespace Form

def profile : Form → List ℚ
  | lit _ => []
  | term a f => a :: f.profile

def weight : Form → ℚ
  | lit _ => 0
  | term a f => if a = 0 then f.weight else |a|

def normed (f : Form) : Form :=
  if f.weight = 0 then lit f.origin else f.scale f.weight⁻¹

theorem weight_nn (f : Form) : 0 ≤ f.weight := by
  induction f with
  | lit q => exact le_rfl
  | term a f ih =>
    rw [weight]
    split
    · exact ih
    exact abs_nonneg _

theorem flat {f : Form} (v : List ℝ) (h : f.weight = 0) :
    f.atPoint v = f.origin := by
  induction f generalizing v with
  | lit q => simp
  | term a f ih =>
    by_cases ha : a = 0
    · rw [weight,ite_eq_left ha] at h
      cases v <;> simp only [atPoint,ha,Rat.cast_zero,zero_mul,zero_add,ih _ h,origin]
    simp [weight,ha] at h

theorem normed_iff (f : Form) (v : List ℝ) :
    0 ≤ f.normed.atPoint v ↔ 0 ≤ f.atPoint v := by
  unfold normed
  split
  next h => rw [lit_val,← flat v h]
  next h =>
    have hp : 0 < (f.weight:ℝ) := by exact_mod_cast lt_of_le_of_ne f.weight_nn (Ne.symm h)
    rw [scale_val,Rat.cast_inv]
    exact (mul_nonneg_iff_of_pos_left (inv_pos.mpr hp))

theorem dominates {f g : Form} (h : f.profile = g.profile) (h' : f.origin ≤ g.origin)
    (v : List ℝ) : f.atPoint v ≤ g.atPoint v := by
  induction f generalizing g v with
  | lit q =>
    cases g with
    | lit r =>
      change q ≤ r at h'
      rw [lit_val,lit_val]
      exact_mod_cast h'
    | term => simp [profile] at h
  | term a f ih =>
    cases g with
    | lit => simp [profile] at h
    | term b g =>
      obtain ⟨rfl,hg⟩ := List.cons.inj h
      cases v with
      | nil => exact ih hg h' _
      | cons x v =>
        rw [atPoint,atPoint]
        exact add_le_add_right (ih hg h' v) _

end Form

end Sumsets.Spectra.Decide
