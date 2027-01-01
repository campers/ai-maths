module

public import Alternant
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

@[expose] public section

/-! A plane in the support and a family of infinitesimal deformations.
Only the square of the cyclotomic equation is needed for the minors. -/

noncomputable section
namespace Froberg
open Matrix MvPolynomial

variable {R : Type} [CommRing R]

def triple (z u v : R) : Fin 4 → R := ![u,z*u,(-1-z)*u,v]

private def shift (j : Fin 5) : ℕ := if j = 0 then 1 else 0

private lemma degrees (j : Fin 5) (i : Fin 4) :
    let n := exponents j i + shift j
    n = 0 ∨ n = 1 ∨ n = 3 ∨ n = 6 ∨ n = 9 := by
  revert j i
  decide

private lemma relation (z : R) (hz : (z^2 + z + 1)^2 = 0) (n : ℕ)
    (hn : n = 0 ∨ n = 1 ∨ n = 3 ∨ n = 6 ∨ n = 9) :
    (2*z+1) + z^n*(-2-z) + (-1-z)^n*(1-z) = 0 := by
  rcases hn with rfl|rfl|rfl|rfl|rfl
  · ring
  · ring
  · ring
  · linear_combination (-2*z^3-3*z^2+3*z+2)*hz
  · linear_combination (6*z^5+15*z^4-15*z^2-6*z)*hz

lemma triple_minor (z u v : R) (hz : (z^2 + z + 1)^2 = 0)
    (hn : 2*z+1 ∈ nonZeroDivisors R) (j : Fin 5) :
    (powerMatrix (triple z u v) (exponents j)).det = 0 := by
  let c := ![2*z+1, z^shift j * (-2-z), (-1-z)^shift j * (1-z), 0]
  have hv : powerMatrix (triple z u v) (exponents j) *ᵥ c = 0 := by
    funext i
    simp only [mulVec,dotProduct,Fin.sum_univ_four,powerMatrix,of_apply,Pi.zero_apply]
    set n := exponents j i
    change u^n*(2*z+1) + (z*u)^n*(z^shift j * (-2-z)) +
      ((-1-z)*u)^n*((-1-z)^shift j * (1-z)) + v^n*0 = 0
    have h := relation z hz (n + shift j) (degrees j i)
    rw [pow_add,pow_add] at h
    rw [mul_pow,mul_pow]
    linear_combination u^n*h
  exact det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hv (i := 0) hn

lemma kill {f : Fin 5 → S} (hf : ReducedAlternants f)
    (φ : S →+* R) (z u v : R) (hx : ∀ i, φ (X i) = triple z u v i)
    (hz : (z^2 + z + 1)^2 = 0) (hn : 2*z+1 ∈ nonZeroDivisors R)
    (hW : φ W ∈ nonZeroDivisors R) : BC f ≤ RingHom.ker φ := by
  rw [BC,Ideal.span_le]
  rintro p ⟨j,rfl⟩
  rw [SetLike.mem_coe,RingHom.mem_ker,← mul_left_mem_nonZeroDivisors_eq_zero_iff hW,
    ← map_mul,hf,map_minor φ _ hx]
  exact triple_minor z u v hz hn j

theorem root : ∃ z : ℂ, z^2+z+1 = 0 := by
  let z := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hp : IsPrimitiveRoot z 3 := by
    simpa [z] using Complex.isPrimitiveRoot_exp 3 (by decide)
  have h := hp.geom_sum_eq_zero (by decide)
  simp [Finset.sum_range_succ] at h
  exact ⟨z,by linear_combination h⟩

lemma simple (z : ℂ) (h : z^2+z+1 = 0) : 2*z+1 ≠ 0 := by
  intro he
  have : (3:ℂ) = 0 := by linear_combination 4*h - (2*z+1)*he
  norm_num at this

lemma distinct (z : ℂ) (hz : z^2+z+1 = 0) :
    Function.Injective (triple z 1 2) ∧ ∀ i, triple z 1 2 i ≠ 0 := by
  have h1 : z ≠ 0 := by intro he; rw [he] at hz; norm_num at hz
  have h2 : z ≠ 1 := by intro he; rw [he] at hz; norm_num at hz
  have h3 : z ≠ 2 := by intro he; rw [he] at hz; norm_num at hz
  have ht : (-1-z)^2 + (-1-z) + 1 = 0 := by linear_combination hz
  have k1 : -1-z ≠ 0 := by intro he; rw [he] at ht; norm_num at ht
  have k2 : -1-z ≠ 1 := by intro he; rw [he] at ht; norm_num at ht
  have k3 : -1-z ≠ 2 := by intro he; rw [he] at ht; norm_num at ht
  have h4 : z ≠ -1-z := by
    intro he
    exact simple z hz (by linear_combination he)
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [triple,h2,h2.symm,h3,h3.symm,k2,k2.symm,k3,k3.symm,h4,h4.symm]
  · intro i
    fin_cases i <;> norm_num [triple,h1,k1]

end Froberg
end
