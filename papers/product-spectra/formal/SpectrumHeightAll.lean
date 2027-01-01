module

public import SpectrumPolynomialHeight
public import SpectrumHeightTail

/-! Lemma 9 for both polynomials throughout an enlarged range of parameters. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.AllRoots
open Polynomial Height NumberField

theorem finite_input : ∃ S : Set ℚ[X], S.Finite ∧
    ∀ N m : ℕ, rangeOf N m → m < 82 →
    ∀ a b r c : ℚ, c = 36/((N:ℚ)-6) → branches a b r c m →
    equation a b r c m ∈ S := by
  let T := ⌊500000*(414/95:ℝ)^82⌋₊
  let X := Iic T ×ˢ Iic (82:ℕ)
  let c : ℕ → ℚ := fun i => 36/((i:ℚ)-6)
  let F : ℕ × ℕ → ℚ[X] := fun u => equation 587 1276 0 (c u.1) u.2
  let G : ℕ × ℕ → ℚ[X] := fun u => equation 1 8 (shift (c u.1) u.2) (c u.1) u.2
  have hx : X.Finite := (finite_Iic _).prod (finite_Iic _)
  refine ⟨F '' X ∪ G '' X,(hx.image _).union (hx.image _),?_⟩
  intro N m h hm a b r t ht hb
  have he : (N,m) ∈ X := by
    refine ⟨Nat.le_floor ?_,hm.le⟩
    exact h.2.2.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 414/95) hm.le) (by norm_num))
  subst t
  rcases hb with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact Or.inl ⟨(N,m),he,rfl⟩
  exact Or.inr ⟨(N,m),he,rfl⟩

theorem uniform_height : UniformHeight := by
  classical
  obtain ⟨S,hS,hsmall⟩ := finite_input
  let T := {p : ℚ[X] | p ∈ S ∧ 0 < p.natDegree}
  have ht : T.Finite := hS.subset (fun _ h => h.1)
  choose B hB using fun p : T => fixed_poly p.val p.property.2
  let : Finite T := ht
  obtain ⟨C,hC⟩ := (finite_range B).bddAbove
  refine ⟨max C 5417,?_⟩
  intro N m h c a b r hb K _ _ z x y hp hq he
  rw [← totalWeight_eq_finrank]
  by_cases hm : 82 ≤ m
  · exact (all_large h hm rfl hb hp hq he).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (wt_nonneg K))
  have hd : 0 < (equation a b r c m).natDegree := by
    rw [degree_eq h.2.1 (h.cap rfl) hb]
    have := h.2.1
    omega
  let P : T := ⟨_,hsmall _ _ h (by omega) a b r c rfl hb,hd⟩
  exact (hB P K z he).trans (mul_le_mul_of_nonneg_right
    ((hC (mem_range_self P)).trans (le_max_left _ _)) (wt_nonneg K))

end Sumsets.Spectra.IntegerFamily.AllRoots
