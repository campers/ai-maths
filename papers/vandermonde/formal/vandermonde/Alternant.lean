module

public import VandermondeQuestion
public import Mathlib.Tactic.LinearCombination
public import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public section

/-! Divide each alternant via the cubic remainders of the four powers. -/

noncomputable section
namespace Froberg
open Matrix MvPolynomial

variable {R : Type} [CommRing R]

private lemma remainder (x : Fin 4 → R) (n : ℕ) :
    ∃ a b c d : R, ∀ i, x i ^ n = a + b*x i + c*x i^2 + d*x i^3 := by
  induction n with
  | zero => exact ⟨1,0,0,0,fun _ => by ring⟩
  | succ n ih =>
    obtain ⟨a,b,c,d,h⟩ := ih
    let u := x 0
    let v := x 1
    let w := x 2
    let z := x 3
    refine ⟨-d*u*v*w*z, a+d*(u*v*w+u*v*z+u*w*z+v*w*z),
      b-d*(u*v+u*w+u*z+v*w+v*z+w*z), c+d*(u+v+w+z), ?_⟩
    intro i
    rw [pow_succ, h]
    have he : (x i-u)*(x i-v)*(x i-w)*(x i-z) = 0 := by
      fin_cases i <;> simp [u,v,w,z]
    linear_combination d * he

lemma alternant_div (x : Fin 4 → R) (e : Fin 4 → ℕ) :
    ∃ d, (vandermonde x).det * d = (powerMatrix x e).det := by
  choose a b c d h using fun i => remainder x (e i)
  let B : Matrix (Fin 4) (Fin 4) R := of fun i => ![a i,b i,c i,d i]
  have he : B * (vandermonde x)ᵀ = powerMatrix x e := by
    ext i j
    simp [powerMatrix, B, Matrix.mul_apply, vandermonde_apply, Fin.sum_univ_four, h i j]
  exact ⟨B.det, by rw [← he, det_mul, det_transpose, mul_comm]⟩

theorem valid : Input := by
  refine ⟨?_,?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · intro d hd
    exact Nat.eq_one_of_dvd_one (hd 1)
  · intro j i
    fin_cases j <;> fin_cases i <;> decide

theorem denominator : W ≠ 0 :=
  det_vandermonde_ne_zero_iff.mpr X_injective

theorem quotients : ∃ f, ReducedAlternants f := by
  choose f h using fun i => alternant_div (X : Fin 4 → S) (exponents i)
  exact ⟨f,h⟩

theorem unique {f g : Fin 5 → S} (hg : ReducedAlternants g)
    (hf : ReducedAlternants f) : g = f := by
  funext i
  apply mul_left_cancel₀ denominator
  rw [hg,hf]

lemma map_minor (φ : S →+* R) (x : Fin 4 → R) (h : ∀ i, φ (X i) = x i)
    (e : Fin 4 → ℕ) :
    φ (powerMatrix X e).det = (powerMatrix x e).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  change φ (X j ^ e i) = x j ^ e i
  rw [map_pow,h]

lemma map_W (φ : S →+* R) (x : Fin 4 → R) (h : ∀ i, φ (X i) = x i) :
    φ W = (vandermonde x).det := by
  rw [W, RingHom.map_det]
  congr 1
  ext i j
  change φ (X i ^ j.val) = x i ^ j.val
  rw [map_pow,h]

end Froberg
end
