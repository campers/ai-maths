module

public import SpectrumBinaryDrop

/-! If every root had a different norm, each linear factor would have norm at least its value at zero. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Binary
open Polynomial

variable {x y z t u v : A} {r s : ℝ} {k n m : ℕ}


theorem product_le (z : A) (s : Multiset A) (h : ∀ t ∈ s, ‖t‖ ≠ ‖z‖) :
    ‖(s.map (fun t => 0-t)).prod‖ ≤ ‖(s.map (fun t => z-t)).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    simp only [Multiset.map_cons,Multiset.prod_cons,norm_mul]
    rw [zero_sub,norm_neg]
    refine mul_le_mul ?_ (ih (fun t ht => h t (Multiset.mem_cons_of_mem ht)))
      (norm_nonneg _) (norm_nonneg _)
    rcases lt_or_gt_of_ne (h a (Multiset.mem_cons_self ..)) with ha|ha
    · rw [skip ha]; exact ha.le
    rw [skip' ha]

/-- A norm drop forces a root on the same circle. -/
theorem root_on_circle (p : A[X]) (h : ‖eval z p‖ < ‖eval 0 p‖) :
    ∃ x : A, ‖x‖ = ‖z‖ ∧ eval x p = 0 := by
  have hp : p ≠ 0 := by rintro rfl; simp at h
  by_contra! hn
  have ht : ∀ t ∈ p.roots, ‖t‖ ≠ ‖z‖ :=
    fun t hmem he => hn t he ((mem_roots hp).mp hmem)
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots z,(IsAlgClosed.splits p).eval_eq_prod_roots 0,
    norm_mul,norm_mul] at h
  exact h.not_ge (mul_le_mul_of_nonneg_left (product_le _ _ ht) (norm_nonneg _))

theorem circle (p : ℚ[X]) (h : ‖aeval z p‖ < ‖aeval (0:A) p‖) :
    ∃ x : A, ‖x‖ = ‖z‖ ∧ aeval x p = 0 := by
  simpa only [eval_map,aeval_def] using root_on_circle (z:=z) (p.map (algebraMap ℚ A))
    (by simpa only [eval_map,aeval_def] using h)

theorem Good.root {c : ℚ} (g : Good c) (k : ℕ) :
    ∃ z : A, Radius z (2^k) ∧ aeval z (P c (2*2^k)) = 0 := by
  obtain ⟨x,hx,h⟩ := g.drop k
  obtain ⟨z,hz,he⟩ := circle _ h
  exact ⟨z,⟨hx.size,hz ▸ hx.eq⟩,he⟩

end Sumsets.Spectra.IntegerFamily.Binary
