module

public import SpectrumRatios

/-! An explicit return at the critical dimension in the example following Proposition 4. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Example

variable {s t u : ℝ} {n : ℕ}

@[expose] def length (t : ℝ) := 7/3*(t-2)
@[expose] def after (s t : ℝ) := (s+t-1)/length t

/-- The small positive perturbation on the first line keeps the next cost strictly
below 19/21. The final line expands the remaining gap until the ratio four is safe. -/
@[expose] def select (s u : ℝ) : ℝ :=
  if s ≤ 9/11+u then 40/11+u
  else if s ≤ 83/99 then 4
  else 26/7+4*(19/21-s)

theorem limits (ht : t ∈ Icc (40/11:ℝ) 4) : t ≤ length t ∧ length t ≤ 5 := by
  unfold length
  constructor <;> linarith only [ht.1,ht.2]

theorem length_pos (ht : t ∈ Icc (40/11:ℝ) 4) : 0 < length t :=
  lt_of_lt_of_le (by linarith only [ht.1]) (limits ht).1

theorem bounds (hs : s ∈ Ico (9/11:ℝ) (19/21)) (hu : u ∈ Ioc (0:ℝ) (1/1000)) :
    select s u ∈ Icc (40/11:ℝ) 4 ∧ s + 23/99*(1+select s u) ≤ 2 := by
  unfold select
  split_ifs with h h' <;> simp only [mem_Icc] <;>
    constructor <;> try constructor
  all_goals linarith [hs.1,hs.2,hu.1,hu.2]

theorem next_floor (hs : 9/11 ≤ s) (ht : t ∈ Icc (40/11:ℝ) 4) :
    9/11 ≤ after s t := by
  rw [after,le_div_iff₀ (length_pos ht),length]
  linarith only [ht.2,hs]

theorem next_far (ht : t ∈ Icc (40/11:ℝ) 4) (hs : 9/11 ≤ s)
    (h : 83/99 < s ∨ t ≤ 40/11+1/1000) : 9/11+1/1000 < after s t := by
  rw [after,lt_div_iff₀ (length_pos ht),length]
  rcases h with he|he <;> linarith only [hs,ht.2,he]

theorem four_step (s : ℝ) : after s 4 = 9/11+3/14*(s-9/11) := by
  unfold after length
  ring

theorem fall (hs : 83/99 < s) (hg : s < 19/21) :
    after s (26/7+4*(19/21-s)) ≤ s-(19/21-s)/8 := by
  have ht : 26/7+4*(19/21-s) ∈ Icc (40/11:ℝ) 4 := by constructor <;> linarith
  rw [after,div_le_iff₀ (length_pos ht),length]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hs.le) (sub_nonneg.mpr hg.le),hg]

theorem next_bounds (hs : s ∈ Ico (9/11:ℝ) (19/21)) (hu : u ∈ Ioc (0:ℝ) (1/1000)) :
    after s (select s u) ∈ Ico (9/11:ℝ) (19/21) := by
  have ht := (bounds hs hu).1
  refine ⟨next_floor hs.1 ht,?_⟩
  unfold select at ht ⊢
  split_ifs at ht ⊢ with h h'
  · rw [after,div_lt_iff₀ (length_pos ht),length]
    linarith only [hu.1,h]
  · rw [four_step]
    linarith only [hs.2]
  exact (fall (lt_of_not_ge h') hs.2).trans_lt (by linarith only [hs.2])

theorem preceding (hs : s ∈ Ico (9/11:ℝ) (19/21)) (hu : u ∈ Ioc (0:ℝ) (1/1000))
    (h : after s (select s u) ≤ 9/11+1/1000) : select s u = 4 := by
  have ht := (bounds hs hu).1
  unfold select at ht h ⊢
  split_ifs at ht h ⊢ with he he'
  · exact ((next_far ht hs.1 (Or.inr (by linarith only [hu.2]))).not_ge h).elim
  · rfl
  exact ((next_far ht hs.1 (Or.inl (lt_of_not_ge he'))).not_ge h).elim

end Sumsets.Spectra.Example
