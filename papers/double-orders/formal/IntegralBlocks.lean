module

public import IntegralCost
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.RingTheory.IsAdjoinRoot
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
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
open TorsionCount

/-- A scalar or a primitive element in a finite free algebra over the integers. -/
def ZBlock (m r : ℕ) : Prop :=
  (∃ x : ℤ, IsPrimitiveRoot x m) ∨
    ∃ (A : Type) (_ : CommRing A) (_ : CharZero A)
      (_ : Module.Free ℤ A) (_ : Module.Finite ℤ A) (x : A),
      IsPrimitiveRoot x m ∧ Module.finrank ℤ A ≤ r

variable {m n d r : ℕ}

theorem integral_simple (hm : 0 < m) : ZBlock m m.totient := by
  let : NeZero m := ⟨hm.ne'⟩
  obtain ⟨x,hx⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure ℚ) m
  let S := Algebra.adjoin ℤ ({x} : Set (AlgebraicClosure ℚ))
  have hx' : x ∈ S := Algebra.subset_adjoin (Set.mem_singleton x)
  let pb := Algebra.adjoin.powerBasis' (hx.isIntegral hm)
  let : Module.Free ℤ S := Module.Free.of_basis pb.basis
  let : Module.Finite ℤ S := pb.finite
  refine Or.inr ⟨S,inferInstance,inferInstance,inferInstance,inferInstance,⟨x,hx'⟩,?_,?_⟩
  · exact IsPrimitiveRoot.of_map_of_injective (f := S.val) hx Subtype.val_injective
  have ht := pb.finrank
  unfold pb at ht
  refine ht.trans_le ?_
  rw [Algebra.adjoin.powerBasis'_dim,← Polynomial.cyclotomic_eq_minpoly hx hm,
    Polynomial.natDegree_cyclotomic]

theorem ZBlock.scale {x : ℤ} (hx : IsPrimitiveRoot x m) (h : ZBlock n r)
    (hc : m.Coprime n) (hd : r ≤ d) : ZBlock (m*n) d := by
  rcases h with ⟨y,hy⟩|⟨A,_,_,_,_,y,hy,he⟩
  · exact Or.inl ⟨_,primitive_mul hx hy hc⟩
  have hx' := hx.map_of_injective (show Function.Injective (Int.castRingHom A)
      from Int.cast_injective)
  exact Or.inr ⟨A,inferInstance,inferInstance,inferInstance,inferInstance,_,primitive_mul hx' hy hc,
    he.trans hd⟩

theorem ZBlock.mul (h : ZBlock m d) (h' : ZBlock n r) (hc : m.Coprime n) :
    ZBlock (m*n) (d+r) := by
  rcases h with ⟨x,hx⟩|⟨A,_,_,_,_,x,hx,hd⟩
  · exact h'.scale hx hc (Nat.le_add_left ..)
  rcases h' with ⟨y,hy⟩|⟨B,_,_,_,_,y,hy,he⟩
  · rw [mul_comm]
    exact ZBlock.scale hy (Or.inr
      ⟨A,inferInstance,inferInstance,inferInstance,inferInstance,x,hx,hd⟩) hc.symm (Nat.le_add_right ..)
  refine Or.inr ⟨A × B,inferInstance,inferInstance,inferInstance,inferInstance,(x,y),?_,?_⟩
  · rw [IsPrimitiveRoot.iff_orderOf,Prod.orderOf_mk,IsPrimitiveRoot.iff_orderOf.mp hx,
      IsPrimitiveRoot.iff_orderOf.mp hy,hc.lcm_eq_mul]
  rw [Module.finrank_prod]
  exact Nat.add_le_add hd he

theorem integral_slots (s : Finset (TorsionCount.primes m)) :
    ZBlock (∏ i ∈ s, factor m i) (∑ i ∈ s, (factor m i).totient) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty]
    exact Or.inl ⟨1,by simp⟩
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi]
    have hp := (by decide : 0 < 2).trans (factor_large i)
    exact (integral_simple hp).mul ih (Nat.coprime_prod_right_iff.mpr
      fun j hj => factor_coprime m (by rintro rfl; contradiction))

theorem integral_block (hm : 0 < m) : ZBlock m (weight m) := by
  rw [weight_eq]
  have hb := integral_slots (m := m) univ
  obtain h|⟨h,ho⟩ := factorization_slots hm.ne'
  · rwa [← h] at hb
  have hc : Nat.Coprime 2 (∏ i, factor m i) :=
    Nat.coprime_prod_right_iff.mpr fun i _ => Nat.coprime_two_left.mpr (ho i)
  have hb' := hb.scale (IsPrimitiveRoot.neg_one (R := ℤ) 0 (by decide)) hc le_rfl
  rwa [← h] at hb'

end MaxOrder.Packing
