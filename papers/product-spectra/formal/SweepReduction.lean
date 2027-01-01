module

public import SweepPolynomials

/-! Coefficient reduction and the zero test in the binomial algebra. -/

public section
namespace Sumsets.Spectra.IntegerFamily.Certificates
open Polynomial

noncomputable section

variable {d p t g code : ℕ} {l : List Triple}
variable {K : Type*} [Field K] [CharP K p]

theorem cast_remainder (hp : 0 < p) (z : ℤ) :
    (((z % (p:ℤ)).toNat : ℕ) : K) = z := by
  have he := congrArg (fun x : ℤ => (x:K)) (Int.emod_add_mul_ediv z p)
  rw [← Int.cast_natCast,Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
  simpa only [Int.cast_add,Int.cast_mul,Int.cast_natCast,CharP.cast_eq_zero K p,zero_mul,add_zero]
    using he

theorem integral_mod (hp : 0 < p) {x : ℕ} (h : t ≡ x [MOD p]) (l : List Triple) :
    (integral x l).map (Int.castRingHom K) = (small p t l).map (Nat.castRingHom K) := by
  induction l with
  | nil => simp [integral,small]
  | cons a l ih =>
    simp only [integral,small,Polynomial.map_add,Polynomial.map_mul,map_C,map_X,ih]
    congr 2
    change ((a.1 + (a.2.1+a.2.2*(x:ℤ))*x:ℤ):K) = (reduced p t a:K)
    rw [reduced,cast_remainder hp]
    simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,(CharP.natCast_eq_natCast K p).mpr h]

theorem nonzero_mod (hp : 0 < p) (h : atBase p t 0 l ≠ 0) :
    (small p t l).map (Nat.castRingHom K) ≠ 0 := by
  intro he
  have hn := congrArg (eval ((Nat.castRingHom K) 0)) he
  rw [eval_map,eval₂_at_apply,small_eval,eval_zero] at hn
  exact (small_zero hp t l).not_ge
    (Nat.le_of_dvd (Nat.pos_of_ne_zero h) ((CharP.cast_eq_zero_iff K p _).mp hn))

theorem root_mod (hd : 2 ≤ d) (hu : d ≤ 10) (hp : 0 < p) (hu' : p ≤ 65536)
    (hg : g < p) (hl : l.length ≤ d+1)
    (hz : multiples p (atBase p t (packed code d) l % (radix^d-g)) d)
    (y : K) (hy : y^d = g) :
    ((small p t l).map (Nat.castRingHom K)).eval
      (((unpack code d).map (Nat.castRingHom K)).eval y) = 0 := by
  let U := (small p t l).comp (unpack code d)
  have hf : (small p t l).natDegree ≤ d := (small_degree _ _ _).trans (by omega)
  have hh : (unpack code d).natDegree ≤ 10 := (unpack_degree _ _).trans (by omega)
  have ha : U.natDegree ≤ d*10 := natDegree_comp_le.trans (Nat.mul_le_mul hf hh)
  have hb : (unpack code d).eval 1 ≤ 2^20 := (unpack_size _ _).trans (by omega)
  have hc : (small p t l).eval 1 ≤ 2^20 :=
    (small_size hp _ _).trans ((Nat.mul_le_mul (by omega : l.length ≤ 11) hu').trans (by decide))
  have he : U.eval 1 ≤ (2^20)^11 := by
    unfold U
    rw [eval_comp]
    refine (eval_bound _ hf _ _ hb (by decide)).trans ?_
    exact (Nat.mul_le_mul hc (Nat.pow_le_pow_right (by decide : 0 < 2^20) hu)).trans
      (by decide)
  have hd' : 0 < d := by omega
  obtain ⟨hm,hr⟩ := exact_wrap (g:=g) hd' (by omega) ha he
  have hv : multiples p ((wrap d g U).eval radix) d := by
    rw [hm]
    unfold U
    rw [eval_comp,unpack_eval,small_eval]
    exact hz
  have heq := eval_wrap (U:=U) (g:=g) (Nat.castRingHom K) hy
  rw [eval₂_eq_eval_map,zero_of_digits hr (short hd') hv,eval_zero] at heq
  rw [eval_map,eval_map]
  exact (eval₂_comp _).symm.trans heq.symm

end

end Sumsets.Spectra.IntegerFamily.Certificates
