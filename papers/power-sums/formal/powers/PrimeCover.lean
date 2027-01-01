module

public import PrimeGrade

@[expose] public section

namespace PowerSum
open MvPolynomial

local notation "R" => MvPolynomial (Fin 4) ℂ
local notation:max "I" n:max => (Ideal.span {ps 2, ps n} : Ideal R)

private theorem permute_ps (e : Equiv.Perm (Fin 4)) (d : ℕ) :
    renameEquiv ℂ e (ps d) = ps d := by
  simp only [ps, map_sum, map_pow, renameEquiv_apply, rename_X]
  exact Equiv.sum_comp e (fun i => (X i : R) ^ d)

private theorem permute_mem (e : Equiv.Perm (Fin 4)) (n : ℕ) (f : R) (hf : f ∈ I n) :
    renameEquiv ℂ e f ∈ I n := by
  obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.mp hf
  rw [map_add, map_mul, map_mul, permute_ps, permute_ps]
  exact Ideal.mem_span_pair.mpr ⟨_, _, rfl⟩

/-- Any ordered pair of distinct coordinates can occupy the last two
positions without changing either relation in the quotient. -/
theorem pair_cover (n : ℕ) (i j : Fin 4) (hij : i ≠ j) :
    ∃ π : R →+* (R ⧸ I n), Function.Surjective π ∧ (∀ f, π f = 0 ↔ f ∈ I n) ∧
      π (X 2) = Ideal.Quotient.mk (I n) (X i) ∧
      π (X 3) = Ideal.Quotient.mk (I n) (X j) := by
  let τ := Equiv.swap 2 i
  let e := τ.trans (Equiv.swap (τ 3) j)
  have he2 : e 2 = i := by
    have ht : τ 2 ≠ τ 3 := τ.injective.ne (by decide)
    have hi : τ 2 = i := Equiv.swap_apply_left _ _
    exact (Equiv.swap_apply_of_ne_of_ne ht (hi.symm ▸ hij)).trans hi
  have he3 : e 3 = j := Equiv.swap_apply_left _ _
  let π := Ideal.Quotient.mk (I n)
  refine ⟨π.comp (renameEquiv ℂ e).toAlgHom.toRingHom,
    Ideal.Quotient.mk_surjective.comp (renameEquiv ℂ e).surjective, ?_, ?_, ?_⟩
  · intro f
    change π (renameEquiv ℂ e f) = 0 ↔ f ∈ I n
    rw [Ideal.Quotient.eq_zero_iff_mem]
    refine ⟨fun h => ?_, permute_mem e n f⟩
    have hf := permute_mem e.symm n _ h
    rwa [← renameEquiv_symm, AlgEquiv.symm_apply_apply] at hf
  · change π (renameEquiv ℂ e (X 2)) = π (X i)
    rw [renameEquiv_apply, rename_X, he2]
  · change π (renameEquiv ℂ e (X 3)) = π (X j)
    rw [renameEquiv_apply, rename_X, he3]

/-- The defining relations kill no coordinate. -/
theorem coord_ne (n : ℕ) (hn : 2 < n) (i : Fin 4) :
    Ideal.Quotient.mk (I n) (X i) ≠ 0 := by
  intro h
  have hd := quadric_low (show 1 < n by omega) (isHomogeneous_X ℂ i)
    (Ideal.Quotient.eq_zero_iff_mem.mp h)
  exact X_ne_zero i (quadric_quot_no_lines _ (isHomogeneous_X ℂ i) hd)

end PowerSum
