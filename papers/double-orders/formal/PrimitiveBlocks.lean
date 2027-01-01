module

public import ExactField
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

/-!
# Primitive roots in small algebras

A factor already defined over the coefficient field can multiply a
coprime block at no extra cost. Two positive costs add by taking a
product algebra. Left multiplication then gives an invertible matrix.
-/

open Finset IntermediateField
open scoped MatrixGroups
noncomputable section
namespace TorsionCount

def Block (K : Type) [Field K] (n d : ℕ) : Prop :=
  (∃ x : K, IsPrimitiveRoot x n) ∨
  ∃ (A : Type) (_ : CommRing A) (_ : Nontrivial A) (_ : Algebra K A)
    (_ : FiniteDimensional K A) (x : A), IsPrimitiveRoot x n ∧ Module.finrank K A ≤ d

variable {K : Type} [Field K] {n m d e : ℕ}

lemma primitive_mul {A : Type*} [CommMonoid A] {x y : A}
    (hx : IsPrimitiveRoot x n) (hy : IsPrimitiveRoot y m) (hc : n.Coprime m) :
    IsPrimitiveRoot (x*y) (n*m) := by
  rw [IsPrimitiveRoot.iff_orderOf] at hx hy ⊢
  rw [(Commute.all _ _).orderOf_mul_eq_mul_orderOf_of_coprime,hx,hy]
  rwa [hx,hy]

lemma Block.scalar {x : K} (hx : IsPrimitiveRoot x n) (h : Block K m e)
    (hc : n.Coprime m) (hd : e ≤ d) : Block K (n*m) d := by
  rcases h with ⟨y,hy⟩|⟨A,_,_,_,_,y,hy,he⟩
  · exact Or.inl ⟨_, primitive_mul hx hy hc⟩
  exact Or.inr ⟨A,inferInstance,inferInstance,inferInstance,inferInstance,_,primitive_mul (hx.map_of_injective
    (algebraMap K A).injective) hy hc,he.trans hd⟩

lemma Block.mul (h : Block K n d) (h' : Block K m e) (hc : n.Coprime m) :
    Block K (n*m) (d+e) := by
  rcases h with ⟨x,hx⟩|⟨A,_,_,_,_,x,hx,hd⟩
  · exact h'.scalar hx hc (Nat.le_add_left ..)
  rcases h' with ⟨y,hy⟩|⟨B,_,_,_,_,y,hy,he⟩
  · rw [mul_comm]
    exact Block.scalar hy (Or.inr ⟨A,inferInstance,inferInstance,inferInstance,inferInstance,x,hx,hd⟩) hc.symm (Nat.le_add_right ..)
  refine Or.inr ⟨A × B,inferInstance,inferInstance,inferInstance,inferInstance,(x,y),?_,?_⟩
  · rw [IsPrimitiveRoot.iff_orderOf,Prod.orderOf_mk,IsPrimitiveRoot.iff_orderOf.mp hx,
      IsPrimitiveRoot.iff_orderOf.mp hy, hc.lcm_eq_mul]
  rw [Module.finrank_prod]
  exact Nat.add_le_add hd he

variable {F : Type} [Field F] [Algebra K F] [FiniteDimensional K F]

lemma block_simple (K : Type) [Field K] [Algebra K F] [FiniteDimensional K F] {x : F}
    (hx : IsPrimitiveRoot x n) :
    Block K n (expense (Module.finrank K K⟮x⟯)) := by
  unfold expense
  split
  · refine Or.inr ⟨K⟮x⟯,inferInstance,inferInstance,inferInstance,inferInstance,
      ⟨x,mem_adjoin_simple_self K x⟩,?_,le_rfl⟩
    exact IsPrimitiveRoot.of_map_of_injective (f := (K⟮x⟯).val) hx (K⟮x⟯).val.injective
  have hp : 0 < Module.finrank K K⟮x⟯ := Module.finrank_pos
  have he : K⟮x⟯ = ⊥ := finrank_eq_one_iff.mp (by omega)
  have hm := mem_adjoin_simple_self K x
  rw [he,IntermediateField.mem_bot] at hm
  obtain ⟨y,rfl⟩ := hm
  exact Or.inl ⟨y,hx.of_map_of_injective (algebraMap K F).injective⟩

lemma blocks {ι : Type*} {q : ι → ℕ} {z : ι → F}
    (hz : ∀ i, IsPrimitiveRoot (z i) (q i))
    (hc : Pairwise fun i j ↦ (q i).Coprime (q j)) (s : Finset ι) :
    Block K (∏ i ∈ s, q i) (∑ i ∈ s, expense (Module.finrank K K⟮z i⟯)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty]
    exact Or.inl ⟨1,by simp⟩
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi]
    exact (block_simple K (hz i)).mul ih (Nat.coprime_prod_right_iff.mpr
      fun j hj ↦ hc (by rintro rfl; contradiction))

lemma alg_matrix {B : Type} [CommRing B] [Algebra K B] [FiniteDimensional K B]
    {y : B} (hy : orderOf y = n) (hn : 0 < n) (hr : Module.finrank K B = d) :
    ∃ g : GL (Fin d) K, orderOf g = n := by
  let b := Module.finBasisOfFinrankEq K B hr
  let f := (LinearMap.toMatrixAlgEquiv b).toAlgHom.comp (Algebra.lmul K B)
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

lemma primitive_matrix {A : Type} [CommRing A] [Algebra K A] [FiniteDimensional K A]
    {x : A} (hx : IsPrimitiveRoot x n) (hn : 0 < n) (hd : Module.finrank K A ≤ d) :
    ∃ g : GL (Fin d) K, orderOf g = n := by
  let t := d - Module.finrank K A
  let B := A × (Fin t → K)
  let y : B := (x,1)
  have hy : orderOf y = n := by
    rw [show y = (x,1) from rfl,Prod.orderOf_mk,IsPrimitiveRoot.iff_orderOf.mp hx,
      orderOf_one, Nat.lcm_one_right]
  have hr : Module.finrank K B = d := by
    change Module.finrank K (A × (Fin t → K)) = d
    rw [Module.finrank_prod,Module.finrank_pi,Fintype.card_fin]
    exact Nat.add_sub_of_le hd
  exact alg_matrix hy hn hr

lemma Block.matrix (h : Block K n e) (hn : 0 < n) (hd : 0 < d) (he : e ≤ d) :
    ∃ g : GL (Fin d) K, orderOf g = n := by
  rcases h with ⟨x,hx⟩|⟨A,_,_,_,_,x,hx,ha⟩
  · exact primitive_matrix hx hn (by rw [Module.finrank_self]; exact hd)
  exact primitive_matrix hx hn (ha.trans he)

def hasMatrix (n k d : ℕ) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : NumberField L), Module.finrank ℚ L = k ∧
    ∃ g : GL (Fin d) L, orderOf g = n

theorem degree_upper {k : ℕ} (hn : 0 < n) (hk : 0 < k) (hd : 0 < d)
    (hh : hasAllocation n k d) : hasMatrix n k d := by
  obtain ⟨E,_,_,_,L,he,z,hz,hs⟩ := degree_witness hn hk hh
  refine ⟨L,inferInstance,NumberField.mk,he,?_⟩
  have hb := blocks (K := L) hz (factor_coprime n) univ
  obtain h|⟨h,ho⟩ := factorization_slots hn.ne'
  · rw [← h] at hb
    exact hb.matrix hn hd hs
  have hc : Nat.Coprime 2 (∏ i, factor n i) :=
    Nat.coprime_prod_right_iff.mpr fun i _ ↦ Nat.coprime_two_left.mpr (ho i)
  have hb' := hb.scalar (IsPrimitiveRoot.neg_one (R := L) 0 (by decide)) hc hs
  rw [← h] at hb'
  exact hb'.matrix hn hd le_rfl

end TorsionCount
