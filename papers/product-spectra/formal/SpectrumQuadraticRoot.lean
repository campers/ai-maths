module

public import SpectrumQuadraticQuestion

/-! A sign change locates the root. A nonsquare discriminant gives the lower degree bound. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Degrees
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Polynomial


theorem between_squares {m N : ℕ} (hl : m*m < N) (hu : N < (m+1)*(m+1)) : ¬ IsSquare N := by
  rintro ⟨r,h⟩
  rw [h] at hl hu
  rcases le_or_gt r m with he|he
  · exact hl.not_ge (Nat.mul_le_mul he he)
  exact hu.not_ge (Nat.mul_le_mul he he)

theorem irrational_root {a b k : ℚ} {N : ℕ} {x : ℝ}
    (hd : (b:ℝ)^2-4*a*k = N) (hn : ¬ IsSquare N)
    (he : (a:ℝ)*x^2-b*x+k = 0) : Irrational x := by
  have h := irrational_sqrt_natCast_iff.mpr hn
  have hs : (2*(a:ℝ)*x-b)^2 = N := by
    linarith only [hd,congrArg (fun w => (a:ℝ)*w) he]
  rw [← hs,Real.sqrt_sq_eq_abs] at h
  rintro ⟨q,rfl⟩
  apply h.ne_rat |2*a*q-b|
  push_cast
  rfl

theorem degree_two {a b k : ℚ} {x : ℝ} (hk : k ≠ 0)
    (he : (a:ℝ)*x^2-b*x+k = 0) (hi : Irrational x) :
    (minpoly ℚ x).natDegree = 2 := by
  let p : ℚ[X] := C a*X^2-C b*X+C k
  have hp : p ≠ 0 := by
    intro h
    apply hk
    simpa [p] using congrArg (eval 0) h
  have hz : aeval x p = 0 := by simpa [p] using he
  have ha : IsAlgebraic ℚ x := ⟨p,hp,hz⟩
  apply le_antisymm
  · refine (natDegree_le_of_dvd (minpoly.dvd ℚ _ hz) hp).trans ?_
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans
      (max_le (natDegree_C_mul_X_pow_le _ _) ((natDegree_C_mul_le _ _).trans ?_))) ?_) <;>
      simp
  apply (minpoly.two_le_natDegree_iff ha.isIntegral).mpr
  rintro ⟨q,h⟩
  exact hi.ne_rat q (by simpa using h.symm)

theorem crossing {a b k l u : ℝ} (h : l < u)
    (hl : 0 < a*l^2-b*l+k) (hu : a*u^2-b*u+k < 0) :
    ∃ x ∈ Ioo l u, a*x^2-b*x+k = 0 := by
  let f := fun x : ℝ => a*x^2-b*x+k
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc' h.le (f:=f)
    (by unfold f; fun_prop) (show 0 ∈ Icc (f u) (f l) from ⟨hu.le,hl.le⟩)
  refine ⟨x,⟨hx.1.lt_of_ne ?_,hx.2.lt_of_ne ?_⟩,he⟩
  · rintro rfl; exact hl.ne he.symm
  rintro rfl; exact hu.ne he

end Sumsets.Spectra.Degrees
