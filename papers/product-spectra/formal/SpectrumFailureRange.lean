module

public import SpectrumDropTest
public import SpectrumUniformScale
public import SpectrumLargeDegree

/-! Cover all exceptional N by a union in the shifted variable. The shift is injective here. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Distribution
open scoped Classical

/-- For the first index take the entire finite range. -/
@[expose] def failedAt (m : ℕ) : Finset ℕ :=
  if m < 2 then Finset.Icc 1 (cutoff m) else
    failures (family false m) (cutoff m) ∪ failures (family true m) (cutoff m)

/-- Positive t through the last index k. -/
@[expose] def through : ℕ → Finset ℕ
  | 0 => ∅
  | k+1 => through k ∪ failedAt (k+1)

theorem in_range {m k t : ℕ} (hm : 1 ≤ m) (hk : m ≤ k) (h : t ∈ failedAt m) :
    t ∈ through k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [through,Finset.mem_union]
    rcases Nat.eq_or_lt_of_le hk with e|e
    · exact .inr (e ▸ h)
    exact .inl (ih (by omega))

theorem from_failure {m t : ℕ} (i : Bool) (hl : 1 ≤ t) (hu : t ≤ cutoff m)
    (h : ¬good (family i m) t) : t ∈ failedAt m := by
  have ht := Finset.mem_Icc.mpr ⟨hl,hu⟩
  rw [failedAt]
  split
  · exact ht
  have hh : t ∈ failures (family i m) (cutoff m) := Finset.mem_filter.mpr ⟨ht,h⟩
  rw [Finset.mem_union]
  cases i
  · exact .inl hh
  exact .inr hh

@[expose] def lastIndex (Y : ℕ) := ⌊Real.log Y/Real.log (414/95)⌋₊

theorem lastIndex_ge {Y m : ℕ} (h : (414/95:ℝ)^m ≤ Y) : m ≤ lastIndex Y := by
  apply Nat.le_floor
  rw [le_div_iff₀ log_ell,← Real.log_pow]
  exact Real.log_le_log (by positivity) h

theorem cover {N Y : ℕ} (h : N ∈ exceptions Y) : N-6 ∈ through (lastIndex Y) := by
  obtain ⟨hr,hd⟩ := Finset.mem_filter.mp h
  have hn := hd.1
  have hy := (Finset.mem_Icc.mp hr).2
  obtain ⟨i,m,hm,hl,hu,hf⟩ := drop_failed hd
  refine in_range hm (lastIndex_ge (hl.trans (by exact_mod_cast hy)))
    (from_failure i (by omega) ?_ hf)
  exact (Nat.sub_le N 6).trans (Nat.le_floor hu)

theorem count_le (Y : ℕ) : (exceptions Y).card ≤ (through (lastIndex Y)).card := by
  apply Finset.card_le_card_of_injOn (fun N => N-6)
  · intro N h
    exact cover h
  intro N h M g e
  have hn : 66822 ≤ N := (show drops N from (Finset.mem_filter.mp h).2).1
  have hm : 66822 ≤ M := (show drops M from (Finset.mem_filter.mp g).2).1
  dsimp only at e
  omega

end Sumsets.Spectra.IntegerFamily.Distribution
