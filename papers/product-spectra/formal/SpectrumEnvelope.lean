module

public import SpectrumOrder

/-! Compare the normalised maxima in (5) directly with powers of denominators, without logarithms. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Cut
open Sumsets.Node Sumsets.MulGrid Sumsets.Back

variable {T L U Y : ℕ → ℝ} {p : ℕ → Node} {l M x d z W D a X : ℝ} {q : ℚ}

structure Starts (Y L : ℕ → ℝ) (D : ℝ) : Prop where
  one : ∀ n, 1 ≤ Y n
  mono : StrictMono Y
  diverges : Tendsto Y atTop atTop
  lo : ∀ n, Y n ^ L n ≤ Y (n+1)
  hi : ∀ n, Y (n+1) ≤ D * Y n ^ L n
  scale : 1 ≤ D

theorem Branch.starts (h : Branch z T L D p) (hD : 1 ≤ D) :
    Starts (fun n => (p n).Q) L D :=
  ⟨fun i => (p i).one,h.mono,h.diverges,fun i => (h.2.2 i).lo,
    fun i => (h.2.2 i).hi,hD⟩

namespace Starts
variable (h : Starts Y L D)
include h

theorem pos (n : ℕ) : 0 < Y n := zero_lt_one.trans_le (h.one n)

theorem before (hx : Y 0 < X) : ∃ n, Y n < X ∧ X ≤ Y (n+1) := by
  classical
  have he : ∃ n, X ≤ Y n := (h.diverges.eventually (eventually_ge_atTop X)).exists
  have hh := Nat.find_spec he
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find he ≠ 0 by
    intro h₁;rw [h₁] at hh;exact hx.not_ge hh)
  exact ⟨k,lt_of_not_ge (Nat.find_min he (by omega)),by rw [hk] at hh;exact hh⟩

variable (r : RangeBounds T L l M) (hx : 1 ≤ x) (hu : Scores T L U x)
include r hx hu

theorem dominates (n : ℕ) : ∀ i < n, Y i^(T i-x) ≤ Y n^U n := by
  induction n with
  | zero => exact fun _ hi => (Nat.not_lt_zero _ hi).elim
  | succ n ih =>
    intro i hi
    have hv := (hu.bounds r hx (n+1)).1
    apply le_trans _ (Real.rpow_le_rpow (Real.rpow_nonneg (h.pos n).le _) (h.lo n) hv)
    rw [← Real.rpow_mul (h.pos n).le,mul_comm (L n),hu.2]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hi|rfl
    · exact (ih i hi).trans (Real.rpow_le_rpow_of_exponent_le (h.one n) (le_max_left _ _))
    exact Real.rpow_le_rpow_of_exponent_le (h.one i) (le_max_right _ _)

/-- A fixed power loss absorbs a bounded rounding factor. It is charged once, even
when the winning score comes from a much earlier denominator. -/
theorem burn {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, Y (n+1)^(U (n+1)-ε) ≤
      Y n^(max (U n) (T n-x)-ε) := by
  have hl := r.1
  filter_upwards [((tendsto_rpow_atTop (mul_pos (sub_pos.mpr hl) he)).comp h.diverges
    ).eventually (eventually_ge_atTop D)] with n hn
  have hp := h.pos n
  have hp' := h.pos (n+1)
  have hD := zero_lt_one.trans_le h.scale
  have hv := hu.bounds r hx (n+1)
  have h₀ : D ≤ Y n^((L n-1)*ε) := le_trans (show D ≤ Y n^((l-1)*ε) from hn)
    (Real.rpow_le_rpow_of_exponent_le (h.one n)
      (mul_le_mul_of_nonneg_right (sub_le_sub_right ((r.2 n).1.trans (r.2 n).2.1) _) he.le))
  rw [Real.rpow_sub hp']
  apply le_trans (div_le_div₀ (by positivity) (Real.rpow_le_rpow hp'.le (h.hi n) hv.1) (by positivity)
    (Real.rpow_le_rpow (by positivity) (h.lo n) he.le))
  rw [Real.mul_rpow hD.le (by positivity),← Real.rpow_mul hp.le,← Real.rpow_mul hp.le]
  apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((Real.rpow_le_self_of_one_le h.scale hv.2).trans h₀) (by positivity)) (by positivity))
  rw [← Real.rpow_add hp,← Real.rpow_sub hp,← hu.2]
  exact le_of_eq (by ring_nf)

theorem winning {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, ∀ᶠ n in atTop, Y n^(U n-ε) ≤ C ∨
      ∃ i < n, Y n^(U n-ε) ≤ Y i^(T i-x) := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp (h.burn r hx hu he)
  refine ⟨Y k^(U k-ε),eventually_atTop.mpr ⟨k,?_⟩⟩
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact Or.inl le_rfl
  | succ n hn ih =>
    have h₁ := hk n hn
    rcases le_total (T n-x) (U n) with hle|hle
    · rw [max_eq_left hle] at h₁
      rcases ih with hb|⟨i,hi,hi'⟩
      · exact Or.inl (h₁.trans hb)
      exact Or.inr ⟨i,Nat.lt_succ_of_lt hi,h₁.trans hi'⟩
    rw [max_eq_right hle] at h₁
    exact Or.inr ⟨n,Nat.lt_succ_self _,h₁.trans (Real.rpow_le_rpow_of_exponent_le
      (h.one n) (sub_le_self _ he.le))⟩

theorem visit (hd : 0 < d) (ha : d < a) (ha' : ∀ᶠ n in atTop, a ≤ U n) :
    ∀ᶠ n in atTop, ∃ i < n, Y n^d ≤ Y i^(T i-x) := by
  obtain ⟨C,hC⟩ := h.winning r hx hu (sub_pos.mpr ha)
  filter_upwards [hC,ha',((tendsto_rpow_atTop hd).comp h.diverges).eventually
    (eventually_gt_atTop C)] with n hn h₁ h₂
  have hb := Real.rpow_le_rpow_of_exponent_le (h.one n)
    (show d ≤ U n-(a-d) by linarith only [h₁])
  obtain ⟨i,hi,h₃⟩ := hn.resolve_left (fun hh => (show C < Y n^d from h₂).not_ge (hb.trans hh))
  exact ⟨i,hi,hb.trans h₃⟩

end Starts
end Sumsets.Spectra.Cut
