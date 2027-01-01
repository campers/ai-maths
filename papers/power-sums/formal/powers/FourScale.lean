module

public import PowerMatch
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

@[expose] public section

/-! Rescaling a vanishing power sum to obtain an independent pair. -/

namespace PowerSum

variable {K F : Type} [Field K] [Field F] [Algebra K F]

private lemma scale_independent {T r : F} (hT : T ≠ 0)
    (h : AlgebraicIndependent K ![T, r]) : AlgebraicIndependent K ![T, T * r] := by
  let e := finSuccEquiv' (1 : Fin 2)
  have he (z : F) : (fun o : Option (Fin 1) => o.elim z ![T]) ∘ e = ![T, z] := by
    funext i
    fin_cases i <;> rfl
  rw [algebraicIndependent_equiv' e (he r), AlgebraicIndependent.option_iff] at h
  rw [algebraicIndependent_equiv' e (he (T * r)), AlgebraicIndependent.option_iff]
  refine ⟨h.1, fun ha => h.2 (IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hT) ?_ ha)⟩
  exact isAlgebraic_algebraMap
    (⟨T, Algebra.subset_adjoin ⟨0, rfl⟩⟩ : Algebra.adjoin K (Set.range ![T]))

/-- Adjoining one indeterminate and normalizing by a nonzero coordinate
preserves all vanishing power sums and makes the indicated pair independent. -/
theorem scale_pair [CharZero K] (x : Fin 4 → F) (i j : Fin 4) (hj : x j ≠ 0)
    (h : ¬IsAlgebraic K (x i / x j)) :
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : Algebra K L) (_ : IsAlgClosed L) (y : Fin 4 → L),
      AlgebraicIndependent K ![y j, y i] ∧
        ∀ k : ℕ, (∑ s, x s ^ k) = 0 → (∑ s, y s ^ k) = 0 := by
  let Q := RatFunc F
  let L := AlgebraicClosure Q
  let f := algebraMap F Q
  let g := IsScalarTower.toAlgHom K Q L
  let T : Q := RatFunc.X
  let z (s : Fin 4) := T * f (x s / x j)
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, fun s => g (z s), ?_, ?_⟩
  · have hr : AlgebraicIndependent K ![x i / x j] :=
      algebraicIndependent_iff_transcendental.mpr h
    have hT : AlgebraicIndependent F ![T] :=
      algebraicIndependent_iff_transcendental.mpr RatFunc.transcendental_X
    have hpair : AlgebraicIndependent K ![T, f (x i / x j)] := by
      have hsum := hr.sumElim_comp hT
      convert hsum.comp finSumFinEquiv.symm finSumFinEquiv.symm.injective using 1
      funext s
      fin_cases s <;> rfl
    have hz := scale_independent RatFunc.X_ne_zero hpair
    have hzj : z j = T := by simp only [z, div_self hj, map_one, mul_one]
    change AlgebraicIndependent K ![g (z j), g (z i)]
    rw [hzj]
    convert hz.map' (f := g) g.injective using 1
    funext s
    fin_cases s <;> rfl
  · intro k hk
    simp only [z, ← map_pow, ← map_sum, mul_pow, div_eq_mul_inv,
      ← Finset.sum_mul, ← Finset.mul_sum, hk, zero_mul, map_zero, mul_zero]

end PowerSum
