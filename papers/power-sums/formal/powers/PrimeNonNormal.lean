module

public import PrimeTaylor
public import PrimeIntegral
public import PrimePhase

@[expose] public section

/-!
# A witness to failure of integral closure

At a cube triple the two defining equations have proportional linear
parts. Keep one tangent direction after eliminating a transverse one.
The quadratic remainder gives divisibility of squares and the tangent
direction disproves divisibility of the elements themselves.
-/

namespace PowerSum
open MvPolynomial
local notation "R" => MvPolynomial (Fin 4) ℂ
local notation:max "I" n:max => (Ideal.span {ps 2,ps n} : Ideal R)

private lemma tangent_ps (n : ℕ) (i : Fin 4) :
    pderiv i (ps n : R) = (n : R) * X i ^ (n - 1) := by
  simp [ps, Pi.single_apply, mul_ite]

private lemma omit_axis {n : ℕ} (hn : 2 < n) (z t : ℂ)
    (hz : z^(n-2) = 1) (ht : t^(n-2) = 1)
    (hs : 1 + z^2 + t^2 = 0) (ht0 : t ≠ 0)
    (w : Fin 4 → ℂ) (h0 : w 0 = 1) (h1 : w 1 = z) (h2 : w 2 = t) (h3 : w 3 = 0)
    (c : R) (hc : eval w c ≠ 0) (b : R) :
    c * (X 1 - C z * X 0) - b * X 3 ∉ I n := by
  have hzn : z^n = z^2 := by
    conv_lhs => rw [← Nat.sub_add_cancel hn.le, pow_add,hz,one_mul]
  have htn : t^n = t^2 := by
    conv_lhs => rw [← Nat.sub_add_cancel hn.le, pow_add,ht,one_mul]
  have hzn' : z^(n-1) = z := by
    rw [show n-1 = n-2+1 by omega, pow_add,hz,one_mul,pow_one]
  have htn' : t^(n-1) = t := by
    rw [show n-1 = n-2+1 by omega, pow_add,ht,one_mul,pow_one]
  have he2 : eval w (ps 2) = 0 := by
    simpa [ps, Fin.sum_univ_four,h0,h1,h2,h3] using hs
  have hen : eval w (ps n) = 0 := by
    simpa [ps, Fin.sum_univ_four,h0,h1,h2,h3,hzn,htn,zero_pow (by omega : n ≠ 0)] using hs
  intro h
  obtain ⟨a,d,he⟩ := Ideal.mem_span_pair.mp h
  have first := congrArg (fun x : R => eval w (pderiv 1 x)) he
  have second := congrArg (fun x : R => eval w (pderiv 2 x)) he
  simp [tangent_ps, he2, hen, h0, h1, h2, h3, hzn', htn'] at first second
  exact mul_ne_zero hc ht0 (by linear_combination z * second - t * first)

private lemma cube (n : ℕ) (h3 : 3 ∣ n - 2) :
    ∃ z t : ℂ, z^(n - 2) = 1 ∧ t^(n - 2) = 1 ∧ 1 + z^2 + t^2 = 0 ∧ t ≠ 0 := by
  let z := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hp : IsPrimitiveRoot z 3 := by
    simpa [z] using Complex.isPrimitiveRoot_exp 3 (by decide)
  have hz := (hp.pow_eq_one_iff_dvd _).mpr h3
  refine ⟨z,z^2,hz,by rw [← pow_mul, mul_comm, pow_mul, hz, one_pow],?_,?_⟩
  · have hs := hp.geom_sum_eq_zero (by decide)
    simp [Finset.sum_range_succ] at hs
    linear_combination hs + z * hp.pow_eq_one
  · exact pow_ne_zero _ (hp.ne_zero (by decide))

private lemma eliminate {p r v u y D E A B T : R}
    (hp : p = D*y+E*v+u^2)
    (hr : A*v^2+B*y^2+T*u^2 ∈ Ideal.span {p,r}) :
    (D^2*A+E^2*B)*v^2+(D^2*T+B*(2*E*v+u^2))*u^2 ∈ Ideal.span {p,r} := by
  obtain ⟨a,b,h⟩ := Ideal.mem_span_pair.mp hr
  refine Ideal.mem_span_pair.mpr ⟨D^2*a+B*(E*v+u^2-D*y),D^2*b,?_⟩
  linear_combination D^2*h+B*(E*v+u^2-D*y)*hp

/-- If the quadric pair is prime, a cube triple detects nonnormality. -/
theorem quadric_non_normal (n : ℕ) (hn : 2 < n) (h3 : 3 ∣ n - 2)
    [hI : (I n).IsPrime] : ¬ IsIntegrallyClosed (R ⧸ I n) := by
  obtain ⟨z,t,hz,ht,hs,ht0⟩ := cube n h3
  let w := ![(1 : ℂ),z,t,0]
  let u : R := X 3
  let v : R := X 1 - C z * X 0
  let y : R := X 2 - C t * X 0
  let D : R := X 2 + C t * X 0
  let E : R := X 1 + C z * X 0
  let T : R := 2 * u^(n-2) - (n : R) * X 0^(n-2)
  have hp' : (1 : R) + (C z)^2 + (C t)^2 = 0 := by
    simpa only [map_add,map_one,map_pow,map_zero] using congrArg (C : ℂ →+* R) hs
  have hp : (ps 2 : R) = D*y + E*v + u^2 := by
    simp only [ps, Fin.sum_univ_four,D,E,y,v,u]
    linear_combination (X 0)^2 * hp'
  obtain ⟨A,ha,hea⟩ := phase_taylor n hn 1 z hz w rfl rfl
  obtain ⟨B,hb,heb⟩ := phase_taylor n hn 2 t ht w rfl rfl
  have hnn (s : ℂ) (hh : s^(n-2) = 1) :
      ((C s * X 0)^n : R) = C s ^ 2 * X 0^n := by
    have hz' : s^n = s^2 := by
      conv_lhs => rw [← Nat.sub_add_cancel hn.le, pow_add,hh,one_mul]
    rw [mul_pow, ← map_pow, hz', map_pow]
  rw [hnn z hz] at ha
  rw [hnn t ht] at hb
  have hr : A*v^2+B*y^2+T*u^2 ∈ I n := by
    refine Ideal.mem_span_pair.mpr ⟨-((n : R) * X 0^(n-2)),2,?_⟩
    simp only [ps,Fin.sum_univ_four,T,u,v,y]
    have hpow (i : Fin 4) : (X i^(n-2)*X i^2 : R) = X i ^ n := by
      rw [← pow_add, Nat.sub_add_cancel hn.le]
    linear_combination ha + hb + (2*(X 0)^n - n * (X 0)^(n-2) * (X 0)^2) * hp' -
      2*hpow 3
  apply frac_non_normal _ _ _ _ _ (eliminate hp hr)
  apply omit_axis hn z t hz ht hs ht0 w rfl rfl rfl rfl
  simp only [map_add, map_mul, map_pow, hea, heb, D, E, eval_X, eval_C]
  change (t+t*1)^2 * ((n:ℂ) * ((n:ℂ)-2)) + (z+z*1)^2 * ((n:ℂ) * ((n:ℂ)-2)) ≠ 0
  rw [show (t+t*1)^2 * ((n:ℂ) * ((n:ℂ)-2)) + (z+z*1)^2 * ((n:ℂ) * ((n:ℂ)-2)) =
      -4 * n * ((n:ℂ)-2) by linear_combination 4 * (n:ℂ) * ((n:ℂ)-2) * hs]
  have hnc : (n:ℂ) ≠ 2 := by exact_mod_cast (show n ≠ 2 by omega)
  exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast (show n ≠ 0 by omega)))
    (sub_ne_zero.mpr hnc)

end PowerSum
