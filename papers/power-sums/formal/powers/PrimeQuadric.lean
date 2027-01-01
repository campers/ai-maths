module

public import FourCoprime
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Division

@[expose] public section

noncomputable section
namespace PowerSum
open MvPolynomial

local notation "R" => MvPolynomial (Fin 4) ℂ

private def rotate : R →ₐ[ℂ] R :=
  aeval ![X 0 + X 1, C Complex.I * X 0, X 2, X 3]

private theorem reflectUnit {f : R} (h : IsUnit (rotate f)) : IsUnit f := by
  let τ : R →ₐ[ℂ] R :=
    aeval ![-C Complex.I * X 1, X 0 + C Complex.I * X 1, X 2, X 3]
  have hi : (C Complex.I : R) ^ 2 = -1 := by rw [← map_pow, Complex.I_sq, map_neg, map_one]
  have he : τ.comp rotate = AlgHom.id ℂ R := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [τ, rotate]
    ring_nf
    rw [hi]
    ring
  have hf : τ (rotate f) = f := DFunLike.congr_fun he f
  rw [← hf]
  exact h.map τ

private def Q : R := X 0 * X 1 + X 0 * X 1 + X 1 ^ 2 + X 2 ^ 2 + X 3 ^ 2

private theorem rotate_quad : rotate (ps 2) = Q := by
  have hi : (C Complex.I : R) ^ 2 = -1 := by rw [← map_pow, Complex.I_sq, map_neg, map_one]
  simp only [rotate, ps, Fin.sum_univ_four, map_add, map_pow, aeval_X]
  change (X 0 + X 1) ^ 2 + (C Complex.I * X 0) ^ 2 + X 2 ^ 2 + X 3 ^ 2 = Q
  rw [mul_pow, hi, Q]
  ring

private theorem degree_Q : Q.degreeOf 0 ≤ 1 := by
  have hd : degreeOf 0 (X 0 * X 1 : R) = 1 := by
    rw [degreeOf_mul_X_of_ne _ (show (0 : Fin 4) ≠ 1 by decide), degreeOf_X_self]
  unfold Q
  repeat' first
    | refine (degreeOf_add_le ..).trans (max_le ?_ ?_)
    | exact hd.le
    | rw [degreeOf_X_pow_of_ne _ (by decide)]; decide

private theorem X_one_not_dvd_Q : ¬(X 1 : R) ∣ Q := by
  intro h
  have h' := map_dvd (eval ![0, 0, 1, (0 : ℂ)]) h
  norm_num [Q] at h'

private theorem Q_unit {f g : R} (h : Q = f * g) (hd : f.degreeOf 0 = 0) : IsUnit f := by
  have hm : (0 : Fin 4) ∉ f.vars := fun h0 => mem_vars_iff_degreeOf_ne_zero.mp h0 hd
  have hdQ : pderiv 0 Q = 2 * X 1 := by
    simp [Q]
    ring
  have h2 : IsUnit (2 : R) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (show (2 : ℂ) ≠ 0 by norm_num)).map
      (C : ℂ →+* R)
  have hf : f ∣ X 1 := by
    rw [← h2.dvd_mul_left, ← hdQ, h, pderiv_mul, pderiv_eq_zero_of_notMem_vars hm, zero_mul,
      zero_add]
    exact dvd_mul_right _ _
  rcases prime_X.irreducible.dvd_iff.mp hf with hu | hx
  · exact hu
  exact (X_one_not_dvd_Q (hx.dvd.trans ⟨g, h⟩)).elim

/-- After an invertible linear change the quadric has degree one in
the first coordinate. A factor independent of that coordinate divides
the slope, hence it is a unit since the slope's only prime divisor does
not divide the quadric. -/
theorem quadric_prime : Prime (ps 2 : R) := by
  apply Irreducible.prime
  constructor
  · intro h
    have h' := h.map (eval (fun _ => (0 : ℂ)))
    simp [ps] at h'
  intro f g h
  have he : Q = rotate f * rotate g := by rw [← rotate_quad, h, map_mul]
  have hn : rotate f * rotate g ≠ 0 := by
    rw [← he]
    exact fun h0 => X_one_not_dvd_Q (h0 ▸ dvd_zero _)
  have hd := degree_Q
  rw [he, degreeOf_mul_eq (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at hd
  by_cases hf : (rotate f).degreeOf 0 = 0
  · exact Or.inl (reflectUnit (Q_unit he hf))
  · exact Or.inr (reflectUnit (Q_unit (he.trans (mul_comm _ _)) (by omega)))

/-- No nonzero homogeneous linear form vanishes in the quadric quotient. -/
theorem quadric_quot_no_lines (f : R) (h : f.IsHomogeneous 1) (hf : ps 2 ∣ f) : f = 0 := by
  by_contra hn
  have hq : (ps 2 : R).IsHomogeneous 2 := by
    apply IsHomogeneous.sum
    intro i _
    simpa using (isHomogeneous_X ℂ i).pow 2
  have hd := totalDegree_le_of_dvd_of_isDomain hf hn
  rw [hq.totalDegree quadric_prime.ne_zero, h.totalDegree hn] at hd
  omega

end PowerSum
