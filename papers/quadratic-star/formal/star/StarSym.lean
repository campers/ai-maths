module

public import StarRing
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
public import Mathlib.RingTheory.Kaehler.Basic

/-!
# The symmetric algebra of the Kähler differentials

Identify the explicit presentation by the nine relations and their
directional derivatives with the actual symmetric algebra. The reverse
map uses the universal properties of Kähler differentials and symmetric
algebras, with the universal tangent vector encoded in a dual number.
-/

@[expose] public section
noncomputable section
namespace StarExample

open MvPolynomial

abbrev S (k : Type*) [CommRing k] :=
  SymmetricAlgebra (A k) (KaehlerDifferential k (A k))

variable (k : Type*) [CommRing k]

/-- A differential in the degree-one part of the symmetric algebra. -/
def sigmaD (a : A k) : S k :=
  SymmetricAlgebra.ι (A k) _ (KaehlerDifferential.D k (A k) a)

def sigmaMap : F k →+* S k :=
  atPt ((algebraMap (A k) (S k)).comp (algebraMap k (A k)))
    (fun i => algebraMap (A k) (S k) (xbar k i))
    (fun i => sigmaD k (xbar k i)) 0

@[simp] theorem sigma_base (i : Coord) :
    sigmaMap k (base k i) = algebraMap (A k) (S k) (xbar k i) :=
  at_base ..

@[simp] theorem sigma_vel (i : Coord) :
    sigmaMap k (vel k i) = sigmaD k (xbar k i) :=
  at_vel ..

@[simp] theorem sigma_scale : sigmaMap k (scale k) = 0 :=
  at_scale ..

@[simp] theorem sigma_C (r : k) :
    sigmaMap k (C r) = algebraMap (A k) (S k) (algebraMap k (A k) r) :=
  eval₂Hom_C ..

private theorem sigmaD_add (a b : A k) : sigmaD k (a + b) = sigmaD k a + sigmaD k b := by
  simp [sigmaD]

private theorem sigmaD_sub (a b : A k) : sigmaD k (a - b) = sigmaD k a - sigmaD k b := by
  simp [sigmaD]

private theorem sigmaD_mul (a b : A k) :
    sigmaD k (a * b) =
      algebraMap (A k) (S k) a * sigmaD k b + algebraMap (A k) (S k) b * sigmaD k a := by
  unfold sigmaD
  rw [Derivation.leibniz, map_add, map_smul, map_smul, Algebra.smul_def, Algebra.smul_def]

private theorem sigmaD_eqs (i : Rel) :
    sigmaD k (eqs (xbar k) i) =
      dir (fun j => algebraMap (A k) (S k) (xbar k j))
        (fun j => sigmaD k (xbar k j)) i := by
  cases i <;> simp only [eqs, dir, sigmaD_mul, sigmaD_sub, sub_add_eq_sub_sub]

/-- The symmetric algebra satisfies all the equations in the presentation. -/
theorem symmetric_le_kernel : symmetric k ≤ RingHom.ker (sigmaMap k) := by
  rw [tangent_iff]
  refine ⟨sigma_scale k, ?_, ?_⟩
  · intro i
    have h := congrArg (algebraMap (A k) (S k)) (xbar_on k i)
    cases i <;> simpa only [eqs, map_mul, map_sub, map_zero, sigma_base] using h
  · intro i
    simp only [sigma_base, sigma_vel, ← sigmaD_eqs, xbar_on k i]
    simp [sigmaD]

private theorem sigma_coeff_mem (a : A k) :
    algebraMap (A k) (S k) a ∈ (sigmaMap k).range := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  induction p using MvPolynomial.induction_on with
  | C r => exact ⟨C r, sigma_C k r⟩
  | add p q hp hq =>
    rw [map_add, map_add]
    exact (sigmaMap k).range.add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, map_mul]
    exact (sigmaMap k).range.mul_mem hp ⟨base k i, sigma_base k i⟩

private theorem sigmaD_mem (a : A k) : sigmaD k a ∈ (sigmaMap k).range := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  induction p using MvPolynomial.induction_on with
  | C r =>
    change sigmaD k (algebraMap k (A k) r) ∈ (sigmaMap k).range
    simp [sigmaD]
  | add p q hp hq =>
    rw [map_add, sigmaD_add]
    exact (sigmaMap k).range.add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, sigmaD_mul]
    exact (sigmaMap k).range.add_mem
      ((sigmaMap k).range.mul_mem (sigma_coeff_mem k _) ⟨vel k i, sigma_vel k i⟩)
      ((sigmaMap k).range.mul_mem (sigma_coeff_mem k _) hp)

/-- The base variables and their differentials generate the symmetric algebra. -/
theorem sigma_surjective : Function.Surjective (sigmaMap k) := by
  intro x
  apply RingHom.mem_range.mp
  induction x using SymmetricAlgebra.induction with
  | algebraMap a => exact sigma_coeff_mem k a
  | ι m =>
    have hm : m ∈ Submodule.span (A k) (Set.range (KaehlerDifferential.D k (A k))) := by
      rw [KaehlerDifferential.span_range_derivation]
      exact Submodule.mem_top
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
    · rintro _ ⟨a, rfl⟩
      exact sigmaD_mem k a
    · rw [map_zero]
      exact (sigmaMap k).range.zero_mem
    · intro x y _ _ hx hy
      rw [map_add]
      exact (sigmaMap k).range.add_mem hx hy
    · intro a x _ hx
      rw [map_smul, Algebra.smul_def]
      exact (sigmaMap k).range.mul_mem (sigma_coeff_mem k a) hx
  | mul a b ha hb => exact (sigmaMap k).range.mul_mem ha hb
  | add a b ha hb => exact (sigmaMap k).range.add_mem ha hb

namespace Sigma

abbrev Q (k : Type*) [CommRing k] := F k ⧸ symmetric k

def q : F k →+* Q k := Ideal.Quotient.mk (symmetric k)

private theorem tangent :
    q k (scale k) = 0 ∧ Tangent (fun i => q k (base k i)) (fun i => q k (vel k i)) :=
  (tangent_iff (q k)).mp (fun _ h =>
    RingHom.mem_ker.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr h))

def dualPoint : Pt (DualNumber (Q k)) :=
  fun i => ⟨q k (base k i), q k (vel k i)⟩

theorem dualPoint_on : On (dualPoint k) := by
  intro i
  apply TrivSqZeroExt.ext
  · have h := (tangent k).2.1 i
    cases i <;> exact h
  · have h := (tangent k).2.2 i
    have hmul (x y : DualNumber (Q k)) : (x*y).snd = x.fst*y.snd + y.fst*x.snd := by
      rw [TrivSqZeroExt.snd_mul, op_smul_eq_smul, smul_eq_mul, smul_eq_mul]
    cases i <;> simp only [eqs, TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_zero] <;>
      rw [hmul] <;> try rw [hmul]
    all_goals
      simpa only [dir, dualPoint, TrivSqZeroExt.fst_mk, TrivSqZeroExt.snd_mk,
        sub_add_eq_sub_sub] using h

def dualEval : Initial.Poly k →+* DualNumber (Q k) :=
  eval₂Hom ((TrivSqZeroExt.inlHom (Q k) (Q k)).comp (algebraMap k (Q k))) (dualPoint k)

theorem dualEval_zero (p : Initial.Poly k) (hp : p ∈ Initial.quadrics k) :
    dualEval k p = 0 := by
  have h : Initial.quadrics k ≤ RingHom.ker (dualEval k) := by
    rw [Initial.quadrics, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    have hz := dualPoint_on k i
    cases i <;> simpa only [dualEval, Initial.quadric, eqs, map_sub, map_mul, eval₂Hom_X'] using hz
  exact RingHom.mem_ker.mp (h hp)

/-- A point of the original scheme over dual numbers in the presentation ring. -/
def dual : A k →+* DualNumber (Q k) :=
  Ideal.Quotient.lift (Initial.quadrics k) (dualEval k) (dualEval_zero k)

theorem dual_xbar (i : Coord) : dual k (xbar k i) = dualPoint k i := by
  rw [xbar, dual, Ideal.Quotient.lift_mk, dualEval, eval₂Hom_X']

theorem dual_constant (r : k) :
    dual k (algebraMap k (A k) r) = TrivSqZeroExt.inl (algebraMap k (Q k) r) := by
  change dual k (Ideal.Quotient.mk _ (C r)) = _
  rw [dual, Ideal.Quotient.lift_mk, dualEval, eval₂Hom_C]
  rfl

def coeffMap : A k →+* Q k :=
  (TrivSqZeroExt.fstHom (Q k) (Q k) (Q k)).toRingHom.comp (dual k)

local instance : Algebra (A k) (Q k) := (coeffMap k).toAlgebra

local instance : IsScalarTower k (A k) (Q k) :=
  IsScalarTower.of_algebraMap_eq (R := k) (S := A k) (A := Q k) fun r => by
    change _ = (dual k (algebraMap k (A k) r)).fst
    rw [dual_constant]
    rfl

/-- The second component of the dual point is a derivation for the first. -/
def deriv : Derivation k (A k) (Q k) where
  toFun x := (dual k x).snd
  map_add' x y := by rw [map_add, TrivSqZeroExt.snd_add]
  map_smul' r x := by
    rw [Algebra.smul_def, map_mul, dual_constant, TrivSqZeroExt.snd_mul]
    simp
    exact (Algebra.smul_def _ _).symm
  map_one_eq_zero' := by simp
  leibniz' x y := by
    change (dual k (x * y)).snd = x • (dual k y).snd + y • (dual k x).snd
    rw [map_mul, TrivSqZeroExt.snd_mul, op_smul_eq_smul, Algebra.smul_def, Algebra.smul_def]
    rfl

def lift : S k →ₐ[A k] Q k :=
  SymmetricAlgebra.lift (deriv k).liftKaehlerDifferential

theorem lift_sigmaD (x : A k) : lift k (sigmaD k x) = (dual k x).snd := by
  rw [lift, sigmaD, SymmetricAlgebra.lift_ι_apply, Derivation.liftKaehlerDifferential_comp_D]
  rfl

theorem lift_comp_sigma : (lift k).toRingHom.comp (sigmaMap k) = q k := by
  apply MvPolynomial.ringHom_ext
  · intro r
    rw [RingHom.comp_apply, sigma_C]
    change lift k (algebraMap (A k) (S k) _) = _
    rw [AlgHom.commutes]
    change (dual k (algebraMap k (A k) r)).fst = _
    rw [dual_constant]
    rfl
  · intro i
    rw [RingHom.comp_apply]
    cases i with
    | base j =>
      rw [show X (.base j) = base k j from rfl, sigma_base]
      change lift k (algebraMap (A k) (S k) _) = _
      rw [AlgHom.commutes]
      change (dual k (xbar k j)).fst = _
      rw [dual_xbar]
      rfl
    | vel j =>
      rw [show X (.vel j) = vel k j from rfl, sigma_vel]
      change lift k (sigmaD k _) = _
      rw [lift_sigmaD, dual_xbar]
      rfl
    | scale =>
      rw [show X Index.scale = scale k from rfl, sigma_scale, map_zero]
      exact (tangent k).1.symm

end Sigma

/-- The kernel is precisely the presentation ideal, with no field hypothesis. -/
theorem sigma_kernel : RingHom.ker (sigmaMap k) = symmetric k := by
  apply le_antisymm _ (symmetric_le_kernel k)
  intro p hp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change Sigma.q k p = 0
  rw [← Sigma.lift_comp_sigma, RingHom.comp_apply, RingHom.mem_ker.mp hp, map_zero]

end StarExample
