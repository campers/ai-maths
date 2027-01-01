module

public import PowerMatch
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

@[expose] public section

noncomputable section
namespace PowerSum
open MvPolynomial

variable {K : Type} [Field K]

def ps (a : ℕ) : MvPolynomial (Fin 4) K :=
  ∑ i : Fin 4, X i ^ a

private theorem common_minor {A B d : MvPolynomial (Fin 4) K}
    (hA : d ∣ A) (hB : d ∣ B) (i j : Fin 4) :
    d ∣ pderiv i A * pderiv j B - pderiv j A * pderiv i B := by
  obtain ⟨f, rfl⟩ := hA
  obtain ⟨g, rfl⟩ := hB
  refine ⟨d * (pderiv i f * pderiv j g - pderiv j f * pderiv i g) +
    f * (pderiv i d * pderiv j g - pderiv j d * pderiv i g) +
    g * (pderiv i f * pderiv j d - pderiv j f * pderiv i d), ?_⟩
  simp only [pderiv_mul]
  ring

private theorem ps_pderiv (a : ℕ) (i : Fin 4) :
    pderiv i (ps (K := K) a) = (a : MvPolynomial (Fin 4) K) * X i ^ (a - 1) := by
  simp [ps, Pi.single_apply, mul_ite]

variable [CharZero K]

private theorem ps_minor {a b : ℕ} (ha : 0 < a) (hab : a < b)
    {d : MvPolynomial (Fin 4) K} (hA : d ∣ ps a) (hB : d ∣ ps b) (i j : Fin 4) :
    d ∣ X i ^ (a - 1) * X j ^ (a - 1) * (X j ^ (b - a) - X i ^ (b - a)) := by
  have hm := common_minor hA hB i j
  simp only [ps_pderiv] at hm
  have hu : IsUnit ((a : MvPolynomial (Fin 4) K) * b) := by
    have hn : (a : K) * b ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr ha.ne') (Nat.cast_ne_zero.mpr (ha.trans hab).ne')
    simpa only [map_mul, map_natCast] using (isUnit_iff_ne_zero.mpr hn).map C
  apply hu.dvd_mul_left.mp
  rw [show b - 1 = (a - 1) + (b - a) by omega, pow_add, pow_add] at hm
  convert hm using 1
  ring

private theorem ps_minor_degree {a b : ℕ} (ha : 0 < a) (hab : a < b)
    {d : MvPolynomial (Fin 4) K} (hA : d ∣ ps a) (hB : d ∣ ps b)
    (i j k : Fin 4) (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    degreeOf k d = 0 := by
  let M : MvPolynomial (Fin 4) K :=
    X i ^ (a - 1) * X j ^ (a - 1) * (X j ^ (b - a) - X i ^ (b - a))
  have hn : M ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (X_ne_zero i))
      (pow_ne_zero _ (X_ne_zero j))) ?_
    intro h
    have h' := congrArg (eval fun t => if t = i then (0 : K) else 1) h
    simp [hij.symm, zero_pow (Nat.sub_pos_of_lt hab).ne'] at h'
  have hdeg : degreeOf k M = 0 := by
    unfold M
    apply Nat.eq_zero_of_le_zero
    refine (degreeOf_mul_le _ _ _).trans ?_
    rw [degreeOf_mul_X_pow_of_ne _ hkj, degreeOf_X_pow_of_ne _ hki, zero_add]
    simpa only [degreeOf_X_pow_of_ne _ hki, degreeOf_X_pow_of_ne _ hkj, max_self] using
      (degreeOf_sub_le k (X j ^ (b - a) : MvPolynomial (Fin 4) K) (X i ^ (b - a)))
  obtain ⟨r, hr⟩ : d ∣ M := ps_minor ha hab hA hB i j
  rw [hr] at hn hdeg
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at hdeg
  exact Nat.eq_zero_of_add_eq_zero_right hdeg

/-- Distinct positive power sums in four variables are relatively prime.
For every variable, a nonzero minor using two other variables forces
the degree of a common divisor in that variable to be zero. -/
theorem ps_two (a b : ℕ) (ha : 0 < a) (hab : a < b) :
    ps (K := K) a ≠ 0 ∧ ∀ z : MvPolynomial (Fin 4) K, ps a ∣ ps b * z → ps a ∣ z := by
  have hn : ps (K := K) a ≠ 0 := by
    intro h
    have h' := congrArg (eval (fun _ => (1 : K))) h
    norm_num [ps] at h'
  refine ⟨hn, fun z hz => IsRelPrime.dvd_of_dvd_mul_left ?_ hz⟩
  intro d hA hB
  have hd := ne_zero_of_dvd_ne_zero hn hA
  have hv : d.vars = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun k hk =>
      (mem_vars_iff_degreeOf_ne_zero.mp hk) ?_
    by_cases h : k = 0 ∨ k = 1
    · exact ps_minor_degree ha hab hA hB 2 3 k (by decide) (by omega) (by omega)
    · exact ps_minor_degree ha hab hA hB 0 1 k (by decide) (by omega) (by omega)
  have hc := vars_eq_empty_iff_eq_C.mp hv
  rw [hc] at hd ⊢
  exact (isUnit_iff_ne_zero.mpr (C_eq_zero.not.mp hd)).map C

end PowerSum
