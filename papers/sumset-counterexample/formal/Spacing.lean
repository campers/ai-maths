module

public import Windows

/-! Enumerate the children from left to right and bound every gap. -/

public section
noncomputable section
open Set
namespace Sumsets.Window
open Node

variable (t : Window) (c : Node)

def centres : Finset ℝ :=
  (primitive (t.m c) (t.n c)).attach.image fun i => (c.jump i).x

abbrev N : ℕ := (t.centres c).card

theorem count_eq : t.N c = (primitive (t.m c) (t.n c)).card := by
  unfold N centres
  rw [Finset.card_image_of_injective _ c.jump_injective, Finset.card_attach]

theorem count : 256 * t.A^2 * c.Q^(2*t.θ-t.w) ≤ (t.N c : ℝ) := by
  have := t.base
  have := c.positive
  rw [count_eq]
  apply le_trans _ (Nat.cast_le.mpr (primitive_count _ _))
  rw [Nat.cast_mul]
  refine le_trans ?_ (mul_le_mul (t.mlow c) (t.nlow c) (by positivity) (by positivity))
  rw [mul_mul_mul_comm, ← Real.rpow_add c.positive,
    show t.θ-1+(t.θ-t.w+1) = 2*t.θ-t.w by ring]
  exact le_of_eq (by ring)

theorem Npos : 0 < t.N c := by
  have := t.base
  have := c.positive
  have h : (0 : ℝ) < t.N c := lt_of_lt_of_le (by positivity) (t.count c)
  exact_mod_cast h

theorem exists_choice (i : Fin (t.N c)) :
    ∃ j : t.Choice c, (c.jump j).x = (t.centres c).orderEmbOfFin rfl i := by
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp ((t.centres c).orderEmbOfFin_mem rfl i)
  exact ⟨j,hj⟩

def pick (i : Fin (t.N c)) : t.Choice c := (t.exists_choice c i).choose
def child (i : Fin (t.N c)) : Node := c.jump (t.pick c i)

theorem monotone : StrictMono fun i => (t.child c i).x := by
  have he (i) : (t.child c i).x = (t.centres c).orderEmbOfFin rfl i :=
    (t.exists_choice c i).choose_spec
  intro i j hij
  dsimp only
  rw [he,he]
  exact ((t.centres c).orderEmbOfFin rfl).strictMono hij

theorem lower (i : Fin (t.N c)) :
    256*t.A*c.Q^t.θ ≤ (t.child c i).Q := t.grow c _
theorem upper (i : Fin (t.N c)) :
    (t.child c i).Q ≤ t.R c := t.cap c _
theorem subband (i : Fin (t.N c)) :
    (t.child c i).band t.w ⊆ c.band t.w := t.nested c _

theorem increases (i : Fin (t.N c)) : c.q < (t.child c i).q := by
  have h : c.Q < (t.child c i).Q :=
    lt_of_lt_of_le (by linarith only [c.positive]) (t.twice c (t.pick c i))
  exact_mod_cast h

theorem allowance :
    256 * (t.R c)^t.b ≤ (t.N c : ℝ) * c.Q^t.b := by
  have ha := t.base
  have hp := c.positive
  apply le_trans _ (mul_le_mul_of_nonneg_right (t.count c) (by positivity))
  unfold R
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hp.le,
    mul_assoc (256 * t.A^2), ← Real.rpow_add hp, show 2*t.θ-t.w+t.b = t.θ*t.b by
      linarith only [t.bal], ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left t.slack (by positivity))
    (by positivity)

theorem far {i j : Fin (t.N c)} (h : i ≠ j) : 1 ≤ |(j.val : ℝ)-i.val| := by
  have hn : (j.val : ℤ) ≠ (i.val : ℤ) := by
    intro he
    exact h (Fin.ext (by exact_mod_cast he.symm))
  exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hn)

private theorem ordered_gap (i j : Fin (t.N c)) (h : i.val ≤ j.val) :
    (j.val : ℝ)-i.val ≤ (t.R c)^2 * ((t.child c j).x - (t.child c i).x) := by
  have step {u v : Fin (t.N c)} (huv : u < v) :
      1 ≤ (t.R c)^2 * ((t.child c v).x - (t.child c u).x) := by
    have he : (t.child c u).x < (t.child c v).x := t.monotone c huv
    have hg := rational_gap he.ne'
    rw [abs_of_pos (sub_pos.mpr he)] at hg
    rw [← div_le_iff₀' (by have := t.Rpos c; positivity : 0 < (t.R c)^2)]
    apply le_trans _ hg
    exact one_div_le_one_div_of_le
      (mul_pos (t.child c v).positive (t.child c u).positive)
      (by
        rw [sq]
        exact mul_le_mul (t.upper c v) (t.upper c u) (t.child c u).positive.le (t.Rpos c).le)
  obtain ⟨j,hj⟩ := j
  change i.val ≤ j at h
  induction j, h using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hprev : k < t.N c := by omega
    have hst := step (u := ⟨k,hprev⟩) (v := ⟨k+1,hj⟩) (by exact Nat.lt_succ_self _)
    have hh := ih hprev
    simp only [Nat.cast_add, Nat.cast_one] at hh ⊢
    linarith only [hst,hh]

private theorem radius (i j : Fin (t.N c)) :
    1 / (64 * (t.child c i).Q ^ t.w) ≤
    1 / (4 * ((t.child c i).Q * (t.child c j).Q)) := by
  have hp := (t.child c i).positive
  have hp' := (t.child c j).positive
  apply one_div_le_one_div_of_le (by positivity)
  have h := Real.rpow_le_rpow_of_exponent_le (t.child c i).one t.order.le
  rw [Real.rpow_two] at h
  have hc : (t.child c j).Q ≤ 16 * (t.child c i).Q := by
    have hi := t.upper c j
    unfold R at hi
    linarith only [hi,t.lower c i]
  nlinarith only [h,mul_le_mul_of_nonneg_left hc hp.le]

theorem separate {i j : Fin (t.N c)} (hne : i ≠ j) {x y : ℝ}
    (hx : x ∈ (t.child c i).band t.w) (hy : y ∈ (t.child c j).band t.w) :
    |(j.val : ℝ)-i.val| ≤ 2 * (t.R c)^2 * |x-y| := by
  have hp := (t.child c i).positive
  have hp' := (t.child c j).positive
  have hx' := ((t.child c i).band_iff.mp hx).trans (t.radius c i j)
  have hy' := ((t.child c j).band_iff.mp hy).trans (t.radius c j i)
  rw [mul_comm (t.child c j).Q] at hy'
  have ht := abs_sub_le (t.child c i).x x (t.child c j).x
  rw [abs_sub_comm (t.child c i).x x] at ht
  have hm := abs_sub_le x y (t.child c j).x
  have hi := rational_gap ((t.monotone c).injective.ne hne)
  have he : 4 * (1 / (4 * ((t.child c i).Q * (t.child c j).Q))) =
      1 / ((t.child c i).Q * (t.child c j).Q) := by field_simp
  have hb : |(t.child c i).x - (t.child c j).x| ≤ 2*|x-y| := by
    linarith only [hx',hy',ht,hm,hi,he]
  rw [mul_assoc (2 : ℝ), mul_left_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left hb (sq_nonneg _))
  rcases lt_or_gt_of_ne hne with hij | hji
  · rw [abs_sub_comm (t.child c i).x, abs_of_pos (sub_pos.mpr (t.monotone c hij)),
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hij.le))]
    exact t.ordered_gap c i j hij.le
  · rw [abs_of_pos (sub_pos.mpr (t.monotone c hji)), abs_sub_comm (j.val : ℝ),
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hji.le))]
    exact t.ordered_gap c j i hji.le

end Sumsets.Window
