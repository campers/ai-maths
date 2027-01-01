module

public import SpectrumIdentity
public import SpectrumExample

/-! Comparison lemmas for bounded cost sequences. A positive drift cannot continue indefinitely. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Example

variable {s t u : ℝ} {n : ℕ}

theorem climbs {S : ℕ → ℝ} {b v : ℝ} (hv : 0 < v)
    (h : ∀ᶠ n in atTop, min b (S n+v) ≤ S (n+1)) :
    ∀ᶠ n in atTop, b ≤ S n := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp h
  have hi (m : ℕ) : min b (S k + m*v) ≤ S (k+m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← Nat.add_assoc]
      apply le_trans _ (hk _ (Nat.le_add_right _ _))
      apply le_min (min_le_left _ _)
      rw [← sub_le_iff_le_add]
      apply le_trans _ ih
      push_cast
      rcases le_total b (S k + (m+1:ℝ)*v) with he|he
      · rw [min_eq_left he]
        exact le_min (by linarith) (by linarith)
      rw [min_eq_right he]
      exact le_min (by linarith) (by linarith)
  obtain ⟨m,hm⟩ := exists_nat_gt ((b-S k)/v)
  rw [div_lt_iff₀ hv] at hm
  filter_upwards [eventually_ge_atTop (k+m)] with n hn
  have h₁ := hi (n-k)
  rw [Nat.add_sub_of_le (by omega)] at h₁
  apply le_trans _ h₁
  exact le_min le_rfl (by linarith only [hm,
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (show m ≤ n-k by omega)) hv.le])

theorem escapes {S : ℕ → ℝ} {b v : ℝ} (hv : 0 < v) (hu : ∀ n, S n ≤ 1)
    (h : ∀ᶠ n in atTop, b ≤ S n → S n + v ≤ S (n+1)) :
    ∀ᶠ n in atTop, S n < b := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop k] with n hn
  by_contra! hs
  have hi (m : ℕ) : S n + m*v ≤ S (n+m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← Nat.add_assoc]
      push_cast
      have hh := hk (n+m) (by omega) (hs.trans ((le_add_of_nonneg_right
        (mul_nonneg (Nat.cast_nonneg _) hv.le)).trans ih))
      linarith
  obtain ⟨m,hm⟩ := exists_nat_gt ((1-S n)/v)
  rw [div_lt_iff₀ hv] at hm
  linarith only [hm,hi m,hu (n+m)]

end Sumsets.Spectra.Example
