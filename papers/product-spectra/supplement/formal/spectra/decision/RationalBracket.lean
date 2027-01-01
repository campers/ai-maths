module

public import RationalPairs

/-! Dyadic bounds for the dimension from the exact threshold test. -/

@[expose] public section
namespace Sumsets.Spectra.Decide

open Set MeasureTheory

variable {W d : ℚ} {I : List ℚ} {a : ℚ → ℚ}

theorem passes_iff (hi : ∀ i ∈ I, 1 ≤ i ∧ i < W) (hd : 0 ≤ d) :
    passes W I a d ↔ answer W I a d := by
  unfold passes
  split
  next x y =>
    split
    next h =>
      rw [pair_agreement W x y a d (hi x (by simp)).1 h (hi y (by simp)).2 hd]
      cases Duo.solve W x y (a x) (a y) <;> simp
    exact Iff.rfl
  exact Iff.rfl

theorem bisect_spec (hw : 1 < W) (hi : ∀ i ∈ I, 1 ≤ i ∧ i < W)
    (he : (slice W I a).Nonempty) (n : ℕ) :
    0 ≤ bisect W I a n ∧
    ENNReal.ofReal (bisect W I a n) ≤ dimH (slice W I a) ∧
    dimH (slice W I a) ≤ ENNReal.ofReal ((bisect W I a n + width n : ℚ) : ℝ) := by
  induction n with
  | zero =>
    have h := (dimH_mono (subset_univ (slice W I a))).trans Real.dimH_univ.le
    simpa [bisect,width] using h
  | succ n ih =>
    obtain ⟨h0,hb,ht⟩ := ih
    let q := bisect W I a n
    have hm : 0 ≤ q + width (n+1) := add_nonneg h0 (by unfold width; positivity)
    rw [bisect]
    dsimp only
    split
    next ha =>
      have h := (decision W I a _ hw hi hm).1.mp ((passes_iff hi hm).mp ha)
      have eq : q + width (n+1) + width (n+1) = q + width n := by
        unfold width
        rw [pow_succ]
        ring
      exact ⟨hm,h.2,eq.symm ▸ ht⟩
    next ha =>
      refine ⟨h0,hb,le_of_not_ge ?_⟩
      intro hh
      exact ha ((passes_iff hi hm).mpr ((decision W I a _ hw hi hm).1.mpr ⟨he,hh⟩))

theorem brackets : Brackets := by
  intro W I a n hw hi
  have h : passes W I a 0 ↔ (slice W I a).Nonempty :=
    (passes_iff hi le_rfl).trans (nonempty hw hi)
  rw [bracket]
  split
  next ha =>
    have he := h.mp ha
    refine ⟨iff_of_false (by simp) he.ne_empty,?_⟩
    intro lo hi' eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
    obtain ⟨hz,hb,ht⟩ := bisect_spec hw hi he n
    refine ⟨hz,by simp [width],⟨he,hb,ht⟩,?_⟩
    intro l u hl
    have hc := decision W I a _ hw hi hz
    obtain ⟨hm,hd⟩ := (hc.2 l u hl).mp (hc.1.mpr ⟨he,hb⟩)
    exact ⟨hm,hd,(dimH_mono inter_subset_left).trans ht⟩
  next ha =>
    have he : slice W I a = ∅ := Set.not_nonempty_iff_eq_empty.mp (fun hh => ha (h.mpr hh))
    exact ⟨iff_of_true rfl he,fun _ _ hh => by contradiction⟩

theorem calculation : Calculation := ⟨decision,pair_agreement,brackets⟩

end Sumsets.Spectra.Decide
