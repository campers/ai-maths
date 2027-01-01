module

public import ProductDensity

/-! Separated rational centres and subdivision of the parameter interval. -/

public section
noncomputable section
open Set Filter
open scoped Topology
namespace Sumsets.MulGrid
open Sumsets.Sieve Sumsets.Node

variable {N : ℕ} {P l d C ν D : ℝ} {s : Finset ℚ}

theorem apart {i j : Fin N} (h : i ≠ j) : 1 ≤ |(j.val : ℝ)-i.val| := by
  have hn : (j.val : ℤ) ≠ (i.val : ℤ) := by
    intro he
    exact h (Fin.ext (by exact_mod_cast he.symm))
  exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hn)

theorem ordered_steps {a : Fin N → ℝ} (ha : ∀ i j, i < j → 1 ≤ C * (a j - a i))
    (i j : Fin N) (h : i.val ≤ j.val) :
    (j.val : ℝ)-i.val ≤ C * (a j - a i) := by
  obtain ⟨j,hj⟩ := j
  change i.val ≤ j at h
  induction j, h using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hprev : k < N := by omega
    have hst := ha ⟨k,hprev⟩ ⟨k+1,hj⟩ (by exact Nat.lt_succ_self _)
    have hh := ih hprev
    simp only [Nat.cast_add, Nat.cast_one] at hh ⊢
    linarith only [hst,hh]

@[expose] def loc (s : Finset ℚ) (i : Fin s.card) : ℝ := (s.orderEmbOfFin rfl i : ℚ)

theorem separated (hp : 1 ≤ P)
    (hs : ∀ q ∈ s, ∃ i ∈ Region P C l, (i.2:ℝ)/i.1 = (q:ℝ))
    {i j : Fin s.card} (hne : i ≠ j) {x y : ℝ}
    (hx : |x-loc s i| ≤ 1/(16*P^2)) (hy : |y-loc s j| ≤ 1/(16*P^2)) :
    |(j.val:ℝ)-i.val| ≤ 8*P^2*|x-y| := by
  have hp₀ := zero_lt_one.trans_le hp
  have hf : StrictMono (loc s) := by
    intro u v huv
    exact Rat.cast_lt.mpr ((s.orderEmbOfFin rfl).strictMono huv)
  have hstep (u v : Fin s.card) (huv : u < v) :
      1 ≤ 4*P^2 * (loc s v - loc s u) := by
    obtain ⟨k,hk,he⟩ := hs _ (s.orderEmbOfFin_mem rfl u)
    obtain ⟨k',hk',he'⟩ := hs _ (s.orderEmbOfFin_mem rfl v)
    have heq : loc s u = (k.2:ℝ)/k.1 := he.symm
    have heq' : loc s v = (k'.2:ℝ)/k'.1 := he'.symm
    have hgap : 1/((k'.1:ℝ)*k.1) ≤ |loc s v - loc s u| := by
      rw [heq',heq]
      apply Cover.gap (hp₀.trans hk'.1) (hp₀.trans hk.1)
      rw [← heq',← heq]
      exact (hf huv).ne'
    rw [abs_of_pos (sub_pos.mpr (hf huv))] at hgap
    rw [← div_le_iff₀' (by positivity)]
    apply le_trans _ hgap
    apply one_div_le_one_div_of_le (mul_pos (hp₀.trans hk'.1) (hp₀.trans hk.1))
    exact (mul_le_mul hk'.2.1 hk.2.1 (hp₀.trans hk.1).le (by positivity)).trans_eq (by ring)
  have h₀ : |(j.val:ℝ)-i.val| ≤ 4*P^2*|loc s i-loc s j| := by
    rcases lt_or_gt_of_ne hne with h|h
    · rw [abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr h)),abs_sub_comm,
        abs_of_pos (sub_pos.mpr (hf h))]
      exact ordered_steps hstep i j h.le
    rw [abs_sub_comm (j.val:ℝ),abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr h)),
      abs_of_pos (sub_pos.mpr (hf h))]
    exact ordered_steps hstep j i h.le
  have he : 4*P^2*(1/(16*P^2)) = 1/4 := by field_simp; ring
  have h₁ := abs_sub_le (loc s i) x (loc s j)
  rw [abs_sub_comm (loc s i) x] at h₁
  have h₂ : |loc s i-loc s j| ≤ 1/(16*P^2)+(|x-y|+1/(16*P^2)) :=
    h₁.trans (add_le_add hx ((abs_sub_le x y _).trans (add_le_add le_rfl hy)))
  linarith only [apart hne,h₀,he,mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 4*P^2)]

section digits

variable (h : 0 < N) (u v : Param)

def chooseDigit (h : 0 < N) (u : Param) : Fin N := ⟨⌊N*u.val⌋₊, by
  rw [Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) u.prop.1)]
  exact mul_lt_of_lt_one_right (Nat.cast_pos.mpr h) u.prop.2⟩

def rest (h : 0 < N) (u : Param) : Param :=
  ⟨N*u.val - (chooseDigit h u).val,
    sub_nonneg.mpr (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) u.prop.1)), by
    change N*u.val - (⌊N*u.val⌋₊ : ℝ) < 1
    linarith only [Nat.lt_floor_add_one ((N:ℝ)*u.val)]⟩

theorem decompose : (chooseDigit h u).val + (rest h u).val = N * u.val := by
  simp [rest]

theorem split (he : chooseDigit h u ≠ chooseDigit h v) :
    N * |u.val-v.val| ≤ 2 * |((chooseDigit h v).val : ℝ)-(chooseDigit h u).val| := by
  have hf := apart he
  rw [abs_sub_comm u.val,← Nat.abs_cast (R := ℝ) N,← abs_mul,mul_sub,
    ← decompose h,← decompose h,add_sub_add_comm]
  exact (abs_add_le _ _).trans (by linarith only [hf,unit_bound (rest h v) (rest h u)])

theorem unsplit (he : chooseDigit h u = chooseDigit h v) :
    N * |u.val-v.val| = |(rest h u).val-(rest h v).val| := by
  rw [← Nat.abs_cast (R := ℝ) N,← abs_mul,mul_sub,← decompose h,← decompose h,he]
  simp

end digits

end Sumsets.MulGrid
