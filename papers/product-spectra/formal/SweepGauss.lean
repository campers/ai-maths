module

public import SweepCycle
public import SpectrumLargePrimes

/-! Lifting a full orbit to irreducibility over the rationals. The integral polynomial may have content. -/

public section
namespace Sumsets.Spectra.IntegerFamily.Certificates
open Polynomial

variable {d p g : ℕ} [Fact p.Prime] {K : Type*} [Field K] [CharP K p]

theorem orbit_criterion {P : ℤ[X]} {H : K[X]} {y ζ : K}
    (hp : P.natDegree = d) (hd : 0 < d)
    (hn : y ≠ 0) (hz : IsPrimitiveRoot ζ d) (hy : frobenius K p y = ζ*y)
    (hf : frobenius K p ζ = ζ) (hh : H.map (frobenius K p) = H)
    (hl : H.coeff 1 ≠ 0) (hs : H.natDegree < d)
    (he : (P.map (Int.castRingHom K)).eval (H.eval y) = 0)
    (hnz : P.map (Int.castRingHom K) ≠ 0) :
    Irreducible (P.map (algebraMap ℤ ℚ)) := by
  have hfac (A : ℤ[X]) (h : (A.map (Int.castRingHom K)).eval (H.eval y) = 0)
      (ha : A.map (Int.castRingHom K) ≠ 0) : d ≤ A.natDegree :=
    (large_at_image hn hz hy hf hh hl hs (frobenius_fixed _ _) h ha).trans natDegree_map_le
  by_contra hi
  obtain ⟨A,B,h,hA,hB⟩ := Pencil.factors P (by omega) hi
  rw [h,natDegree_mul (ne_zero_of_natDegree_gt hA) (ne_zero_of_natDegree_gt hB)] at hp
  rw [h,Polynomial.map_mul] at he hnz
  rw [eval_mul] at he
  rcases mul_eq_zero.mp he with ha|hb
  · have := hfac A ha (left_ne_zero_of_mul hnz)
    omega
  · have := hfac B hb (right_ne_zero_of_mul hnz)
    omega

/-- One witness in the extension suffices. The order and the linear term
control the field degree of the witness, even if the input is not monic. -/
theorem modular_root {P : ℤ[X]} {h : ℕ[X]} (hp : P.natDegree = d) (ht : cycleTest d p g)
    (hl : h.coeff 1 % p ≠ 0) (hs : h.natDegree < d)
    (he : ∀ (K : Type) [Field K] [CharP K p] (y : K), y^d = g →
      (P.map (Int.castRingHom K)).eval ((h.map (Nat.castRingHom K)).eval y) = 0)
    (hnz : ∀ (K : Type) [Field K] [CharP K p], P.map (Int.castRingHom K) ≠ 0) :
    Irreducible (P.map (algebraMap ℤ ℚ)) := by
  let K := AlgebraicClosure (ZMod p)
  obtain ⟨y,ζ,hu,hn,hz,hy,hf⟩ := rotations (K:=K) ht
  refine orbit_criterion hp (lt_of_le_of_lt (Nat.zero_le _) hs) hn hz hy hf
    (frobenius_fixed (Nat.castRingHom K) h) ?_ (natDegree_map_le.trans_lt hs)
    (he K y hu) (hnz K)
  rw [coeff_map]
  exact fun e => hl (Nat.mod_eq_zero_of_dvd ((CharP.cast_eq_zero_iff K p _).mp e))

end Sumsets.Spectra.IntegerFamily.Certificates
