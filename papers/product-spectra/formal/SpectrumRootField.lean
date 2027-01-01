module

public import SpectrumHeightAll

/-! One field simultaneously contains any two chosen complex roots and the eigenvalues for both. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.AllRoots
open Polynomial Height NumberField

/-- The eigenvalue condition is realised over a number field for every root. -/
@[expose] def BoundedBy (B : ℝ) (p : ℚ[X]) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (z x y : K), x+y = z → x*y = 14-2*z →
    aeval z p = 0 → logHeight₁ z ≤ B*Module.finrank ℚ K

theorem companion {z : ℂ} (hz : IsIntegral ℚ z) :
    ∃ u : ℂ, u^2 = z^2+8*z-56 ∧ IsIntegral ℚ u := by
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (z^2+8*z-56) (by decide : 0 < (2:ℕ))
  have h₁ : IsIntegral ℚ (8:ℂ) := by
    simpa using (isIntegral_algebraMap (A:=ℂ) (x:=(8:ℚ)))
  have h₂ : IsIntegral ℚ (56:ℂ) := by
    simpa using (isIntegral_algebraMap (A:=ℂ) (x:=(56:ℚ)))
  refine ⟨u,hu,IsIntegral.of_pow (n:=2) (by decide) ?_⟩
  rw [hu]
  exact ((hz.pow 2).add (h₁.mul hz)).sub h₂

theorem lift_root {p : ℚ[X]} {u z : ℂ} {B : ℝ} (h : BoundedBy B p) (K : IntermediateField ℚ ℂ)
    [NumberField K] (hz : z ∈ K) (hu : u ∈ K) (he : aeval z p = 0)
    (hd : u^2 = z^2+8*z-56) : logHeight₁ (⟨z,hz⟩:K) ≤ B*wt K := by
  let Z : K := ⟨z,hz⟩
  let U : K := ⟨u,hu⟩
  rw [wt,totalWeight_eq_finrank]
  refine h K Z ((Z+U)/2) ((Z-U)/2) (by ring) ?_ ?_
  · have hf : U^2 = Z^2+8*Z-56 := by
      apply K.val.injective
      simp only [map_pow,map_sub,map_add,map_mul,map_ofNat]
      exact hd
    linear_combination -hf/4
  apply K.val.injective
  change K.val (aeval Z p) = K.val 0
  rw [← aeval_algHom_apply K.val,map_zero]
  exact he

theorem joint {p : ℚ[X]} {z w : ℂ} {B : ℝ}
    (h : BoundedBy B p) (hp : p ≠ 0) (hz : aeval z p = 0) (hw : aeval w p = 0) :
    ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K) (x y : K),
      K.val x = z ∧ K.val y = w ∧ logHeight₁ x ≤ B*wt K ∧ logHeight₁ y ≤ B*wt K := by
  have zi := IsAlgebraic.isIntegral (K:=ℚ) (x:=z) ⟨_,hp,hz⟩
  have wi := IsAlgebraic.isIntegral (K:=ℚ) (x:=w) ⟨_,hp,hw⟩
  obtain ⟨u,hu,ui⟩ := companion zi
  obtain ⟨v,hv,vi⟩ := companion wi
  let S : Set ℂ := {z,w,u,v}
  let K := IntermediateField.adjoin ℚ S
  have hf : S.Finite := by simp [S]
  let : Finite S := hf
  let : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin (by
    intro t ht
    simp only [S,mem_insert_iff,mem_singleton_iff] at ht
    rcases ht with rfl|rfl|rfl|rfl <;> assumption)
  let instanceK : NumberField K := {}
  have ha : ∀ t ∈ S, t ∈ K := fun _ hx => IntermediateField.subset_adjoin ℚ S hx
  have hz' := ha z (by simp [S])
  have hw' := ha w (by simp [S])
  exact ⟨K,instanceK,⟨z,hz'⟩,⟨w,hw'⟩,rfl,rfl,lift_root h K hz' (ha u (by simp [S])) hz hu,
    lift_root h K hw' (ha v (by simp [S])) hw hv⟩

end Sumsets.Spectra.IntegerFamily.AllRoots
