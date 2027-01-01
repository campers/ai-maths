module

public import SpectrumGauge

/-! Two rational spacing estimates for each denominator band. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Cut
open Sumsets.Back Sumsets.Node Sumsets.MulGrid

variable {a X Y R B η z u v : ℝ} {q : ℚ} {c e : Node}

/-- X is the reciprocal parent width up to a constant. The child denominators
are at most R. The intermediate denominator is in [B,2B). -/
@[expose] def block (a X R B η : ℝ) : Set ℝ :=
  if B ≤ 2*R*η then ⋃ y ∈ Cover.Centres a X (2*B), Cover.Centres y (B^2/η) R else ∅

theorem block_count (hX : 0 < X) (hB : 0 < B) (hw : X ≤ B^2)
    (he : 0 < η) (he' : η ≤ 1) :
    Count (block a X R B η) (136*η*R^2/X) := by
  unfold block
  split
  next h =>
    have hR : 0 ≤ R := by
      by_contra! hn
      exact (hB.trans_le h).not_ge (mul_nonpos_of_nonpos_of_nonneg (by linarith) he.le)
    have h₀ : B^2 ≤ 4*R^2*η := calc
      _ ≤ (2*R*η)^2 := pow_le_pow_left₀ hB.le h 2
      _ = 4*R^2*η*η := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) he'
    have hc : Count (Cover.Centres a X (2*B)) (17*B^2/X) := by
      apply (Count.centres a hX).up
      field_simp
      linarith only [hw]
    have ht : ∀ y : ℝ, Count (Cover.Centres y (B^2/η) R) (8*R^2*η/B^2) := by
      intro y
      apply (Count.centres y (by positivity)).up
      field_simp
      linarith only [h₀]
    apply (hc.bundle (G := fun y => Cover.Centres y (B^2/η) R)
      (show 0 ≤ 8*R^2*η/B^2 by positivity) (fun y _ => ht y)).up
    exact le_of_eq (by field_simp;ring)
  exact Count.empty (by positivity)

@[expose] def bins (a X R Y : ℝ) (n : ℕ) :=
  ⋃ j < n, block a X R (2^j*Y) (allowance j)

theorem bins_count (hX : 0 < X) (hY : 0 < Y) (hw : X ≤ Y^2) (n : ℕ) :
    Count (bins a X R Y n)
      ((136*R^2/X)*(1/1000000000 - 1/(1000000000*((n:ℝ)+1)))) := by
  induction n with
  | zero =>
    simp only [bins,Nat.not_lt_zero,Set.iUnion_of_empty,Set.iUnion_empty]
    exact Count.empty (by norm_num)
  | succ n ih =>
    have hb : X ≤ ((2:ℝ)^n*Y)^2 :=
      hw.trans (pow_le_pow_left₀ hY.le (le_mul_of_one_le_left hY.le
        (one_le_pow₀ (by norm_num))) 2)
    have hc := block_count (a := a) (R := R) hX (by positivity) hb
      (allowance_pos n) ((allowance_small n).trans (by norm_num))
    have hs : bins a X R Y (n+1) ⊆ bins a X R Y n ∪ block a X R (2^n*Y) (allowance n) := by
      intro x hx
      obtain ⟨j,hj,hh⟩ := mem_iUnion₂.mp hx
      rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with rfl|h
      · exact Or.inr hh
      exact Or.inl (mem_iUnion₂.mpr ⟨j,h,hh⟩)
    refine ((ih.union hc).restrict hs).up (le_of_eq ?_)
    rw [telescope]
    push_cast
    rw [show (n:ℝ)+1+1 = n+2 by ring]
    ring

@[expose] def reject (a X R Y : ℝ) (n : ℕ) :=
  Cover.Centres a (1000000000*X) R ∪ bins a X R Y n

theorem reject_count (hX : 0 < X) (hY : 0 < Y) (hw : X ≤ Y^2)
    (hr : 16777216*X ≤ R^2) (n : ℕ) :
    Count (reject a X R Y n) (R^2/(131072*X)) := by
  have h := (Count.centres a (L := R) (show 0 < 1000000000*X by positivity)).union
    (bins_count (a := a) (R := R) hX hY hw n)
  apply h.up
  have he : 1/1000000000-1/(1000000000*((n:ℝ)+1)) ≤ 1/1000000000 :=
    sub_le_self _ (by positivity)
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left he (by positivity))).trans
  field_simp
  linarith only [hr,hX]

end Sumsets.Spectra.Cut
