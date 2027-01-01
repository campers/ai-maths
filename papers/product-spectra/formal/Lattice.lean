module

public import Primitive

/-! A primitive coefficient pair defines a reduced fraction. Complete it
to a unimodular basis before passing to the next generation. -/

public section
noncomputable section
namespace Sumsets.Node

abbrev Pair (m n : ℕ) := ↥(primitive m n)

variable (c : Node) {m n : ℕ} (i : Pair m n)

theorem bounds : (m < i.val.1 ∧ i.val.1 ≤ 8*m) ∧
    (1 ≤ i.val.2 ∧ i.val.2 ≤ n) ∧ i.val.1.Coprime i.val.2 := primitive_iff.mp i.prop

def numerator : ℤ := i.val.1 * c.p + i.val.2 * c.a
def denom : ℕ := i.val.1 * c.q + i.val.2 * c.b

theorem denom_pos : 0 < c.denom i :=
  (Nat.mul_pos ((Nat.zero_le _).trans_lt (bounds i).1.1) c.pos).trans_le (Nat.le_add_right _ _)

theorem complete :
    ∃ a : ℤ, ∃ b : ℕ, b ≤ c.denom i ∧ |a * c.denom i - c.numerator i * b| = 1 := by
  let k := i.val.1
  let j := i.val.2
  let u := Nat.gcdA k j
  let v := Nat.gcdB k j
  let a := u * c.a - v * c.p
  let b := u * c.b - v * c.q
  let Q := (c.denom i : ℤ)
  have h : 0 < Q := by unfold Q; exact_mod_cast c.denom_pos i
  have h₁ : (k : ℤ)*u + j*v = 1 := by
    rw [← Nat.gcd_eq_gcd_ab, show Nat.gcd k j = 1 from (bounds i).2.2]
    norm_num
  have h₂ : a * Q - c.numerator i * b = c.a * c.q - c.p * c.b := by
    change (u * c.a - v * c.p) * (↑(k * c.q + j * c.b) : ℤ) -
      (k * c.p + j * c.a) * (u * c.b - v * c.q) = _
    push_cast
    linear_combination (c.a * (c.q : ℤ) - c.p * c.b) * h₁
  have h₃ : 0 ≤ b % Q := Int.emod_nonneg _ h.ne'
  refine ⟨a - (b / Q) * c.numerator i, (b % Q).toNat, ?_, ?_⟩
  · have ht := (Int.emod_lt_of_pos b h).le
    rw [← Int.ofNat_le, Int.toNat_of_nonneg h₃]
    exact ht
  · rw [Int.toNat_of_nonneg h₃]
    change |(a - b / Q * c.numerator i) * Q - c.numerator i * (b % Q)| = 1
    have he : (a - b / Q * c.numerator i) * Q - c.numerator i * (b % Q) =
        c.a * c.q - c.p * c.b := by
      linear_combination h₂ - c.numerator i * Int.emod_add_ediv_mul b Q
    rw [he, c.det]

@[expose] def jump : Node where
  p := c.numerator i
  q := c.denom i
  a := (c.complete i).choose
  b := (c.complete i).choose_spec.choose
  pos := c.denom_pos i
  le := (c.complete i).choose_spec.choose_spec.1
  det := (c.complete i).choose_spec.choose_spec.2

theorem jump_den : (c.jump i).Q = (i.val.1 : ℝ) * c.Q + i.val.2 * c.b := by
  simp [Q,jump,denom]

theorem jump_step : |(c.jump i).x - c.x| =
    i.val.2 / (c.Q * (c.jump i).Q) := by
  have h := c.positive
  have hi := (c.jump i).positive
  have he : (c.jump i).x - c.x =
      i.val.2 * ((c.a : ℝ) * c.Q - c.p * c.b) / (c.Q * (c.jump i).Q) := by
    unfold x
    field_simp
    simp only [jump, numerator, denom, Q, Nat.cast_add, Nat.cast_mul, Int.cast_add,
      Int.cast_mul, Int.cast_natCast]
    ring
  rw [he, abs_div, abs_mul, c.det_real, mul_one, abs_of_pos (mul_pos h hi),
    abs_of_nonneg (Nat.cast_nonneg _)]

theorem jump_injective : Function.Injective fun i : Pair m n => (c.jump i).x := by
  intro i j h
  change (c.jump i).x = (c.jump j).x at h
  rw [x, x, div_eq_div_iff (c.jump i).positive.ne' (c.jump j).positive.ne'] at h
  have he : (c.jump i).p * (c.jump j).q = (c.jump j).p * (c.jump i).q := by
    unfold Q at h
    exact_mod_cast h
  have hf : ((i.val.2 : ℤ) * j.val.1 - (j.val.2 : ℤ) * i.val.1) *
      (c.a * c.q - c.p * c.b) = 0 := by
    simp only [jump, numerator, denom, Nat.cast_add, Nat.cast_mul] at he
    linear_combination he
  have hd : c.a * c.q - c.p * c.b ≠ 0 := by
    intro hg
    have := c.det
    rw [hg, abs_zero] at this
    contradiction
  have ht : i.val.2 * j.val.1 = j.val.2 * i.val.1 := by
    exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right hd)
  have hk : i.val.1 = j.val.1 := Nat.dvd_antisymm
    ((bounds i).2.2.dvd_of_dvd_mul_left (ht ▸ dvd_mul_left _ _))
    ((bounds j).2.2.dvd_of_dvd_mul_left (ht.symm ▸ dvd_mul_left _ _))
  rw [hk] at ht
  exact Subtype.ext (Prod.ext hk (Nat.eq_of_mul_eq_mul_right
    ((Nat.zero_le _).trans_lt (bounds j).1.1) ht))

/-- Distinct centres with bounded denominators have an arithmetic gap. -/
theorem rational_gap {c d : Node} (h : c.x ≠ d.x) :
    1 / (c.Q * d.Q) ≤ |c.x - d.x| := by
  have hn : (c.p : ℝ) * d.Q ≠ (d.p : ℝ) * c.Q := by
    exact fun he => h ((div_eq_div_iff c.positive.ne' d.positive.ne').mpr he)
  have ht : (c.p : ℤ) * d.q ≠ (d.p : ℤ) * c.q := by
    unfold Q at hn
    exact_mod_cast hn
  have he : (1 : ℝ) ≤ |(c.p : ℝ) * d.Q - (d.p : ℝ) * c.Q| := by
    unfold Q
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr ht)
  rw [x, x, div_sub_div _ _ c.positive.ne' d.positive.ne', abs_div,
    abs_of_pos (mul_pos c.positive d.positive), mul_comm c.Q d.p]
  exact div_le_div_of_nonneg_right he (mul_pos c.positive d.positive).le

end Sumsets.Node
