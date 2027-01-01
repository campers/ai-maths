module

public import PrimeDepth
public import PrimeGrade

@[expose] public section

namespace PowerSum
open MvPolynomial
local notation "R" => MvPolynomial (Fin 4) ℂ
local notation:max "I" n:max => (Ideal.span {ps 2, ps n} : Ideal R)

noncomputable def planeMap : Polynomial (Polynomial ℂ) →+* R :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (X 0)) (X 1)

/-- Injectivity on constants and cancellation by the variable give
injectivity on the whole polynomial ring. -/
private theorem poly_kernel {A : Type} [CommRing A] (J : Ideal R)
    (u : A →+* R) (x : R) (hc : ∀ a z, x * z + u a ∈ J → a = 0)
    (hx : ∀ z, x * z ∈ J → z ∈ J) (f : Polynomial A)
    (hf : Polynomial.eval₂RingHom u x f ∈ J) : f = 0 := by
  induction h : f.natDegree using Nat.strong_induction_on generalizing f with
  | ind d ih =>
    have he := congrArg (Polynomial.eval₂RingHom u x) (Polynomial.X_mul_divX_add f)
    rw [map_add, map_mul] at he
    change Polynomial.eval₂ u x Polynomial.X * Polynomial.eval₂ u x f.divX +
      Polynomial.eval₂ u x (Polynomial.C (f.coeff 0)) = Polynomial.eval₂ u x f at he
    rw [Polynomial.eval₂_X, Polynomial.eval₂_C] at he
    change Polynomial.eval₂ u x f ∈ J at hf
    have hc0 := hc (f.coeff 0) (Polynomial.eval₂ u x f.divX) (by rw [he]; exact hf)
    by_cases hzero : d = 0
    · rw [Polynomial.eq_C_of_natDegree_eq_zero (h.trans hzero), hc0, map_zero]
    have hdiv : f.divX = 0 := by
      refine ih f.divX.natDegree (by rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one]; omega)
        f.divX ?_ rfl
      apply hx
      rw [← he, hc0, map_zero, add_zero] at hf
      exact hf
    rw [← Polynomial.X_mul_divX_add f, hc0, hdiv, map_zero, mul_zero, zero_add]

private theorem axis_kernel (n : ℕ) (hn : 2 < n) (ho : Odd n ∨ 4 ∣ n)
    (f : Polynomial ℂ) (hf : Polynomial.eval₂RingHom C (X 0) f ∈ I n ⊔ Ideal.span {X 1}) :
    f = 0 := by
  apply poly_kernel _ C (X 0) _ _ f hf
  · intro a z h
    obtain ⟨p, hp, q, hq, he⟩ := Submodule.mem_sup.mp h
    obtain ⟨b, c, hbc⟩ := Ideal.mem_span_pair.mp hp
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp hq
    rw [← hbc, hs] at he
    have h0 := congrArg (eval (fun _ => (0 : ℂ))) he
    simpa [ps, zero_pow (by omega : n ≠ 0)] using h0.symm
  · intro z h
    obtain ⟨p, hp, q, hq, he⟩ := Submodule.mem_sup.mp h
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp hq
    rw [hs] at he
    obtain ⟨w, _, hw⟩ := lift_xy n hn ho s z (by
      rw [show X 1 * s - X 0 * z = -p by linear_combination he]
      exact (I n).neg_mem hp)
    exact Submodule.mem_sup.mpr ⟨z - X 1 * w, hw, X 1 * w,
      Ideal.mem_span_singleton.mpr (dvd_mul_right _ _), sub_add_cancel _ _⟩

/-- The coordinate projection onto X 0 and X 1 is dominant. -/
theorem plane_kernel (n : ℕ) (hn : 2 < n) (ho : Odd n ∨ 4 ∣ n) [hI : (I n).IsPrime]
    (f : Polynomial (Polynomial ℂ)) (hf : planeMap f ∈ I n) : f = 0 := by
  apply poly_kernel _ (Polynomial.eval₂RingHom C (X 0)) (X 1) _ _ f hf
  · intro a z h
    apply axis_kernel n hn ho
    exact Submodule.mem_sup.mpr ⟨_, h, -(X 1 * z), Ideal.mem_span_singleton.mpr
      (dvd_neg.mpr (dvd_mul_right _ _)), by ring⟩
  · intro z h
    refine (hI.mem_or_mem h).resolve_left fun hx => (X_ne_zero 1 : (X 1 : R) ≠ 0) ?_
    exact quadric_quot_no_lines _ (isHomogeneous_X ℂ 1)
      (quadric_low (by omega : 1 < n) (isHomogeneous_X ℂ 1) hx)

end PowerSum
