module

public import SpectrumPlaneQuestion

/-! Changes of coordinates, including the parameter specialisation in the external estimate. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Distribution
open Polynomial

variable {R S : Type*} [CommRing R] [CommRing S] {m : ℕ}

theorem map_grow (f : R →+* S) (a b z : R) (m : ℕ) :
    f (grow a b z m).1 = (grow (f a) (f b) (f z) m).1 ∧
    f (grow a b z m).2 = (grow (f a) (f b) (f z) m).2 := by
  induction m with
  | zero => simp [grow]
  | succ m ih => simp [grow,ih.1,ih.2,map_ofNat]

theorem map_pol (f : R →+* S) (b : Bool) (m : ℕ) (z t : R) :
    f (pol b m z t) = pol b m (f z) (f t) := by
  cases b <;> simp [pol,conic,line,coeff₀,coeff₁,coeff₂,offset,map_ofNat,
    (map_grow f _ _ _ _).1,(map_grow f _ _ _ _).2]

/-- Bundle the two changes of coefficient ring as a single homomorphism. -/
@[expose] def coordinates : Plane →+* Polynomial ℤ[X] :=
  (mapRingHom (MvPolynomial.uniqueAlgEquiv ℤ (Fin 1)).toRingHom).comp
    (MvPolynomial.finSuccEquiv ℤ 1).toRingHom

theorem coord_zero : coordinates (MvPolynomial.X 0) = X := by
  simp [coordinates,MvPolynomial.finSuccEquiv_X_zero]

theorem coord_one : coordinates (MvPolynomial.X 1) = C X := by
  rw [show (1:Fin 2) = (0:Fin 1).succ by rfl]
  change Polynomial.map _ ((MvPolynomial.finSuccEquiv ℤ 1) (MvPolynomial.X (0:Fin 1).succ)) = _
  rw [MvPolynomial.finSuccEquiv_X_succ,Polynomial.map_C]
  simp [MvPolynomial.uniqueAlgEquiv_apply]

theorem coordinates_pol (b : Bool) (m : ℕ) :
    asPoly (family b m) = pol b m (X : ℤ[X][X]) (C X) := by
  change coordinates (pol b m _ _) = _
  rw [map_pol,coord_zero,coord_one]

theorem spec (b : Bool) (m : ℕ) (t : ℤ) :
    specialize (family b m) t = pol b m (X : ℚ[X]) (C (t:ℚ)) := by
  rw [specialize,coordinates_pol]
  change mapRingHom (eval₂RingHom (Int.castRingHom ℚ) (t:ℚ)) (pol b m X (C X)) = _
  rw [map_pol]
  simp

end Sumsets.Spectra.IntegerFamily.Distribution
