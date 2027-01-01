module

public import SpectrumPassPast

/-! A lower bound for the elapsed time of any strictly better passage. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Three
open Sumsets.Spectra.Many Family

variable {F : Family} {d c θ : ℝ} {n k : ℕ}

namespace Drive

variable {v : ℝ} (H : Drive F d c θ n) (A : Orbit H.book v)

def mass (m : ℤ) := A.time m*(A.S m+F.x-1)

theorem root_mass (h : A.U F.y 0 = H.book.a F.y) {m : ℤ} (hm : 0 ≤ m) :
    F.σ+F.x-1 ≤ H.mass A m := by
  have ht := A.strict.monotone hm
  have hs := A.mono_length hm
  rw [A.at_zero] at ht
  unfold Orbit.lengthAt at hs
  rw [A.at_zero] at hs
  unfold mass
  linarith only [H.initial A h,hs,mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr H.xp)]

theorem inflate {m : ℤ} {r q : ℝ}
    (hr : F.a < r) (hu : A.S (m+1) < r) (hb : q*(r-F.a) ≤ H.mass A m) :
    q < A.time (m+1) ∧ q*(r+F.x-1) < H.mass A (m+1) := by
  have h₁ := hb.trans (H.spent A m)
  have h₂ : q < A.time (m+1) := lt_of_mul_lt_mul_right
    (h₁.trans_lt (mul_lt_mul_of_pos_left (sub_lt_sub_right hu F.a) (A.positive _))) (sub_nonneg.mpr hr.le)
  refine ⟨h₂,?_⟩
  unfold mass
  linarith only [h₁,mul_lt_mul_of_pos_right h₂ (show 0 < F.a+F.x-1 by linarith only [H.xp,H.ap])]

theorem retreat (full : 0 < k ∨ θ = 1) (hv : d < v) {m : ℤ} (hs : A.S (m+1) < F.S d θ (k+1)) :
    A.S m < F.S d θ k := by
  by_contra! hb
  have ht : A.T m ≤ F.T d θ k := by
    apply le_of_mul_le_mul_left _ H.dp
    linarith only [A.budget m,hb,H.saturated full,mul_le_mul_of_nonneg_right hv.le
      (show 0 ≤ 1+A.T m by linarith only [A.tp m])]
  have hh := A.main m
  change F.x+H.book.a F.x*A.L m ≤ A.T m at hh
  rw [H.ax] at hh
  have hl : A.L m ≤ F.len (F.T d θ k) := by
    rw [len,le_div_iff₀ H.ap]
    linarith only [ht,hh]
  have he := (A.cost m).2
  linarith only [H.save k,he,hh,hb,mul_lt_mul_of_pos_right hs (A.lp m),
    mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr (H.sa (k+1)).le)]

/-- The time and the cost-weighted time advance together. This avoids splitting at m = k. -/
theorem delay (hv : d < v) (h : A.U F.y 0 = H.book.a F.y) (k : ℕ) (m : ℤ) (hm : 0 ≤ m)
    (hs : A.S m < F.S d θ k) :
    F.factor θ * F.Q d θ k < A.time m ∧
    F.factor θ * F.Q d θ k * (F.S d θ k+F.x-1) < H.mass A m := by
  have h₀ : ∀ j : ℕ, ∀ i : ℤ, 0 ≤ i → A.S i < F.S d θ j → 0 < i := by
    intro j i hi hh
    rcases hi.eq_or_lt with rfl|hi
    · exact ((hh.trans_le (H.drop j).2.1).not_ge (H.initial A h)).elim
    exact hi
  induction k generalizing m with
  | zero =>
    have hu := h₀ _ _ hm hs
    obtain ⟨m,rfl⟩ : ∃ i : ℤ, m = i+1 := ⟨m-1,by omega⟩
    apply H.inflate A (H.sa _) hs
    have hb : F.factor θ ≤ F.ell := by
      unfold factor
      split
      · exact le_rfl
      exact H.ell_ge.le
    rw [Q,S,mul_one,mul_comm]
    apply le_trans (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr H.σp.le))
    rw [H.station]
    exact H.root_mass A h (by omega)
  | succ k ih =>
    have hu := h₀ _ _ hm hs
    obtain ⟨m,rfl⟩ : ∃ i : ℤ, m = i+1 := ⟨m-1,by omega⟩
    apply H.inflate A (H.sa _) hs
    rw [Q,← mul_assoc,mul_assoc,mul_comm (F.len _),H.save]
    by_cases full : 0 < k ∨ θ = 1
    · exact (ih m (by omega) (H.retreat A full hv hs)).2.le
    push Not at full
    rw [show k = 0 by omega,factor,ite_eq_right full.2,Q,S,one_mul,one_mul]
    exact H.root_mass A h (by omega)

end Drive
end Sumsets.Spectra.Three
