module

public import SpectrumTestQuestion
public import SpectrumListBasic

/-! Bound both jump counts by products of rational powers. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Many

variable {D : Data} {i j d t v w : ℝ}

open Data

theorem cut_le (hi : i ∈ D.I) : cut D i ≤ 1 := (div_le_one (mp hi)).mpr (bound hi)
theorem cut_pos (hi : i ∈ D.I) (hp : 0 < D.a i) : 0 < cut D i := div_pos hp (mp hi)
theorem cut_eq (hi : i ∈ D.I) : D.M i*cut D i = D.a i := mul_div_cancel₀ _ (mp hi).ne'

variable {c : ℝ} {n : ℕ} {P R : Entry}

theorem Step.grows (h : Step D d c P R) : D.growth*P.p ≤ R.p := by
  obtain ⟨_,_,_,hh,_,hl,_⟩ := h
  exact hh.trans hl

theorem Chain.bound (h : Chain D d c n P R) : D.growth^n*P.p ≤ R.p := by
  induction h with
  | nil => simp
  | snoc _ hs ih =>
    rw [pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih (zero_le_one.trans D.gt.le)).trans hs.grows

theorem Chain.before (h : Chain D d c n P R) (hn : 0 < n) : D.growth^(n-1)*c ≤ R.p := by
  induction h with
  | nil => omega
  | @snoc k P Q R f hs ih =>
    rcases k with _|k
    · obtain ⟨_,_,hh,_,_,hl,_⟩ := hs
      simpa using hh.trans hl
    rw [Nat.add_sub_cancel,pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih (Nat.succ_pos _)) (zero_le_one.trans D.gt.le)).trans hs.grows

theorem counts : Counts := by
  intro D d j hj _ m n P B Q hl hb hr hq
  constructor
  · by_cases h : m = 0
    · simpa [h] using cut_le hj
    exact (hl.before (Nat.pos_of_ne_zero h)).trans_eq hb
  obtain ⟨i,hi,hp,hh⟩ := hq
  have he := hr.bound
  rw [hb,mul_one] at he
  refine ⟨i,hi,hp,?_⟩
  rw [cut,← mul_div_assoc,div_le_one (mp hi),mul_comm]
  exact (mul_le_mul_of_nonneg_left he hp.le).trans hh

end Sumsets.Spectra.Many
