module

public import SpectrumCompact

/-! A product of two bounded-degree polynomials of height one has a coefficient bounded away from zero. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Pencil
open Polynomial Sumsets.Spectra.Many.Centre


/-- Uniform height lower bound for a product, after both factors have been scaled to height one. -/
@[expose] def normal (N : ℕ) (a : ℕ → ℝ) :=
  (∀ j, |a j| ≤ 1) ∧ ∃ i ≤ N, |a i| = 1

@[expose] def conv (a b : ℕ → ℝ) (n : ℕ) :=
  ∑ p ∈ Finset.antidiagonal n, a p.1 * b p.2

theorem first_term {a b : ℕ → ℝ} (ha : ∃ i, a i ≠ 0) (hb : ∃ i, b i ≠ 0) :
    ∃ k, conv a b k ≠ 0 := by
  classical
  let i := Nat.find ha
  let j := Nat.find hb
  refine ⟨i+j,?_⟩
  unfold conv
  rw [Finset.sum_eq_single_of_mem (i,j) (Finset.mem_antidiagonal.mpr rfl)]
  · exact mul_ne_zero (Nat.find_spec ha) (Nat.find_spec hb)
  rintro ⟨r,s⟩ h ht
  have hl : r+s = i+j := Finset.mem_antidiagonal.mp h
  change a r * b s = 0
  by_contra! hne
  have h₁ : i ≤ r := Nat.find_min' ha (left_ne_zero_of_mul hne)
  have h₂ : j ≤ s := Nat.find_min' hb (right_ne_zero_of_mul hne)
  exact ht (Prod.ext (by dsimp; omega) (by dsimp; omega))

def limit (a : ℕ → ℕ → ℝ) (j : ℕ) := limUnder along fun k => a k j

theorem close {N : ℕ} {a : ℕ → ℕ → ℝ} (h : ∀ k, normal N (a k)) (j : ℕ) :
    Tendsto (fun k => a k j) along (𝓝 (limit a j)) :=
  compact (a:=-1) (b:=1) (Eventually.of_forall fun k => abs_le.mp ((h k).1 j))

theorem survives {N : ℕ} {a : ℕ → ℕ → ℝ} (h : ∀ k, normal N (a k)) :
    ∃ i, limit a i ≠ 0 := by
  by_contra! hz
  have hh (i : ℕ) : ∀ᶠ k in along, |a k i| < 1 :=
    (close h i).abs.eventually (gt_mem_nhds (by simp [hz]))
  obtain ⟨k,hk⟩ := ((eventually_all_finset (Finset.range (N+1))).mpr
    (fun i _ => hh i)).exists
  obtain ⟨i,hi,he⟩ := (h k).2
  exact (hk i (Finset.mem_range.mpr (by omega))).ne he

theorem product_bound (N : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a b : ℕ → ℝ, normal N a → normal N b → ∃ i, ε ≤ |conv a b i| := by
  by_contra! h
  choose a b ha hb ht using fun k => h (tol k) (tp k)
  obtain ⟨i,hi⟩ := first_term (survives ha) (survives hb)
  have hl : Tendsto (fun k => conv (a k) (b k) i) along (𝓝 (conv (limit a) (limit b) i)) :=
    tendsto_finsetSum _ fun j _ => (close ha j.1).mul (close hb j.2)
  exact (abs_pos.mpr hi).not_ge
    (le_of_tendsto_of_tendsto hl.abs vanishes (Eventually.of_forall fun k => (ht k i).le))

end Sumsets.Spectra.Pencil
