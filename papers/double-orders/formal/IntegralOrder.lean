module

public import IntegralBlocks
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section
namespace MaxOrder.Packing
open Finset Real

open scoped MatrixGroups

variable {n d : ℕ}

/- The left regular representation, as in TorsionCount.PrimitiveBlocks,
now with an integral basis. -/
lemma z_matrix {B : Type} [CommRing B] [Module.Free ℤ B] [Module.Finite ℤ B]
    {y : B} (hy : orderOf y = n) (hn : 0 < n) (hr : Module.finrank ℤ B = d) :
    ∃ g : GL (Fin d) ℤ, orderOf g = n := by
  let b := Module.finBasisOfFinrankEq ℤ B hr
  let f := (LinearMap.toMatrixAlgEquiv b).toAlgHom.comp (Algebra.lmul ℤ B)
  have hf : Function.Injective f :=
    (LinearMap.toMatrixAlgEquiv b).injective.comp Algebra.lmul_injective
  have ho : orderOf (f y) = n := by
    rw [← hy]
    apply Nat.dvd_antisymm
    · rw [orderOf_dvd_iff_pow_eq_one, ← map_pow, pow_orderOf_eq_one,map_one]
    rw [orderOf_dvd_iff_pow_eq_one]
    apply hf
    rw [map_pow,map_one,pow_orderOf_eq_one]
  have hu : IsUnit (f y) :=
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,by rw [← ho,pow_orderOf_eq_one]⟩).isUnit
  exact ⟨hu.unit,orderOf_units.symm.trans ho⟩

lemma integral_matrix {A : Type} [CommRing A] [Module.Free ℤ A] [Module.Finite ℤ A]
    {x : A} (hx : IsPrimitiveRoot x n) (hn : 0 < n) (hd : Module.finrank ℤ A ≤ d) :
    ∃ g : GL (Fin d) ℤ, orderOf g = n := by
  let t := d - Module.finrank ℤ A
  let B := A × (Fin t → ℤ)
  let y : B := (x,1)
  have hy : orderOf y = n := by
    rw [show y = (x,1) from rfl,Prod.orderOf_mk,IsPrimitiveRoot.iff_orderOf.mp hx,
      orderOf_one, Nat.lcm_one_right]
  have hr : Module.finrank ℤ B = d := by
    change Module.finrank ℤ (A × (Fin t → ℤ)) = d
    rw [Module.finrank_prod,Module.finrank_pi,Fintype.card_fin]
    exact Nat.add_sub_of_le hd
  exact z_matrix hy hn hr


/-- The matrices themselves have entries in ℤ. The dimension is positive
so that the scalar −1 realizes the exceptional order 2. -/
theorem integral_iff (hn : 0 < n) (hd : 0 < d) :
    (∃ g : GL (Fin d) ℤ, orderOf g = n) ↔ expense true n ≤ d := by
  rw [weight_cost,Nat.cast_le]
  constructor
  · rintro ⟨g,hg⟩
    exact integral_necessary hn g hg
  intro he
  rcases integral_block hn with ⟨x,hx⟩|⟨A,_,_,_,_,x,hx,ha⟩
  · exact integral_matrix hx hn (by rw [Module.finrank_self]; exact hd)
  exact integral_matrix hx hn (ha.trans he)

end MaxOrder.Packing
