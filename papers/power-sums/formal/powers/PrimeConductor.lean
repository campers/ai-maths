module

public import PrimeTrace
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section

/-!
# A divided-difference determinant lies in the conductor

Use the trace to move each conjugate term back into the base ring.
Only the inclusion contributes to the determinant sum.
-/

noncomputable section
namespace PowerSum
attribute [local instance] FractionRing.liftAlgebra

private def divPow {S : Type*} [CommRing S] (n : ℕ) (x y : S) :=
  ∑ i ∈ Finset.range n, x^i * y^(n-1-i)

private lemma vanish_det {S : Type*} [Field S] (x y u v : S) (n : ℕ)
    (ha : x^2+y^2=u^2+v^2) (hb : x^n+y^n=u^n+v^n)
    (hne : ¬ (x = u ∧ y = v)) :
    (x+u)*divPow n y v - (y+v)*divPow n x u = 0 := by
  have h : (x+u)*(x-u)+(y+v)*(y-v) = 0 := by linear_combination ha
  have h' : divPow n x u*(x-u)+divPow n y v*(y-v) = 0 := by
    unfold divPow
    rw [geom_sum₂_mul, geom_sum₂_mul]
    linear_combination hb
  by_cases hx : x=u
  · have hy : y ≠ v := fun he => hne ⟨hx,he⟩
    apply mul_right_cancel₀ (sub_ne_zero.mpr hy)
    linear_combination (x+u)*h' - divPow n x u*h
  · apply mul_right_cancel₀ (sub_ne_zero.mpr hx)
    linear_combination divPow n y v*h - (y+v)*h'

variable {B A : Type} [CommRing B] [IsDomain B] [CharZero B] [IsIntegrallyClosed B]
  [CommRing A] [IsDomain A] [Algebra B A] [FaithfulSMul B A] [Module.Finite B A]

local notation "L" => FractionRing A
local notation "Ω" => AlgebraicClosure L
local notation "E" => L →ₐ[FractionRing B] Ω
local notation "j" => algebraMap A L
local notation "ι" => algebraMap L Ω

private lemma div_trace (n : ℕ) (x : A) (w : L) (hw : IsIntegral A w) :
    (∑ σ : E, divPow n (ι (j x)) (σ (j x)) * σ w) ∈ (algebraMap A Ω).range := by
  simp only [divPow, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  refine Subring.sum_mem _ fun i _ => ?_
  rw [← Finset.mul_sum]
  apply Subring.mul_mem
  · rw [← IsScalarTower.algebraMap_apply]
    exact (algebraMap A Ω).range.pow_mem (RingHom.mem_range_self _ _) _
  · have hi := ((show IsIntegral A (j x) from isIntegral_algebraMap).pow (n-1-i)).mul hw
    obtain ⟨b,hb⟩ := integral_trace_sum (B := B) _ hi
    simp only [map_mul,map_pow] at hb
    rw [← hb, IsScalarTower.algebraMap_apply B A Ω]
    exact RingHom.mem_range_self _ _

private lemma row_trace (n : ℕ) (x y : A) (w : L) (hw : IsIntegral A w) :
    (∑ σ : E, (ι (j x) + σ (j x)) * divPow n (ι (j y)) (σ (j y)) * σ w)
      ∈ (algebraMap A Ω).range := by
  have h := div_trace (B := B) n y (j x * w) ((show IsIntegral A (j x) from isIntegral_algebraMap).mul hw)
  simp only [map_mul] at h
  simp only [add_mul,mul_assoc,Finset.sum_add_distrib]
  apply Subring.add_mem
  · rw [← Finset.mul_sum]
    apply Subring.mul_mem _ _ (div_trace (B := B) n y w hw)
    rw [← IsScalarTower.algebraMap_apply]
    exact RingHom.mem_range_self _ _
  · simp_rw [mul_left_comm (divPow n _ _)] at h
    exact h

omit [IsDomain B] [CharZero B] [IsIntegrallyClosed B] [Module.Finite B A] in
private lemma fixed (σ : E) (a : A) (ha : ∃ b : B, algebraMap B A b = a) :
    ι (j a) = σ (j a) := by
  obtain ⟨b,rfl⟩ := ha
  rw [← IsScalarTower.algebraMap_apply B A L,
    IsScalarTower.algebraMap_apply B (FractionRing B) L, σ.commutes,
    ← IsScalarTower.algebraMap_apply (FractionRing B) L Ω]

omit [IsDomain B] [CharZero B] [IsIntegrallyClosed B] [Module.Finite B A] in
private lemma embedding_unique (x y : A) (hgen : Algebra.adjoin B ({x,y} : Set A) = ⊤)
    (σ : E) (hx : ι (j x) = σ (j x)) (hy : ι (j y) = σ (j y)) :
    σ = IsScalarTower.toAlgHom (FractionRing B) L Ω := by
  have eq : σ.toRingHom = ι := by
    refine IsFractionRing.ringHom_ext (A := A) ?_
    intro a
    change σ (j a) = ι (j a)
    symm
    have h : a ∈ Algebra.adjoin B ({x,y} : Set A) := hgen.symm ▸ Algebra.mem_top
    refine Algebra.adjoin_induction (p := fun u _ => ι (j u) = σ (j u)) ?_ ?_ ?_ ?_ h
    · rintro u (rfl|hu)
      · exact hx
      · rw [Set.mem_singleton_iff.mp hu]
        exact hy
    · intro b
      exact fixed σ _ ⟨b,rfl⟩
    · intros a b _ _ ha hb
      rw [map_add,map_add,map_add,ha,hb]
    · intros a b _ _ ha hb
      rw [map_mul,map_mul,map_mul,ha,hb]
  exact AlgHom.ext fun w => DFunLike.congr_fun eq w

/-- The Jacobian factor times any integral fraction is in the ring. -/
theorem conductor_minor (n : ℕ) (hn : 2 < n) (x y : A)
    (hgen : Algebra.adjoin B ({x,y} : Set A) = ⊤)
    (ha : ∃ b : B, algebraMap B A b = x^2 + y^2)
    (hb : ∃ b : B, algebraMap B A b = x^n + y^n)
    (w : L) (hw : IsIntegral A w) :
    j ((2*n : A) * (x*y*(y^(n-2)-x^(n-2)))) * w ∈ (algebraMap A L).range := by
  let δ (σ : E) := (ι (j x) + σ (j x)) * divPow n (ι (j y)) (σ (j y)) -
    (ι (j y) + σ (j y)) * divPow n (ι (j x)) (σ (j x))
  let e : E := IsScalarTower.toAlgHom (FractionRing B) L Ω
  have hz (σ : E) (hs : σ ≠ e) : δ σ = 0 := by
    apply vanish_det
    · simpa only [map_add,map_pow] using fixed σ _ ha
    · simpa only [map_add,map_pow] using fixed σ _ hb
    · exact fun h => hs (embedding_unique x y hgen σ h.1 h.2)
  have hd : (∑ σ : E, δ σ * σ w) ∈ (algebraMap A Ω).range := by
    simp only [δ, sub_mul,Finset.sum_sub_distrib]
    exact Subring.sub_mem _ (row_trace (B := B) n x y w hw) (row_trace (B := B) n y x w hw)
  rw [Finset.sum_eq_single_of_mem e (Finset.mem_univ _)
    (fun σ _ hs => by rw [hz σ hs,zero_mul])] at hd
  obtain ⟨a, ha⟩ := hd
  refine ⟨a, (algebraMap L Ω).injective ?_⟩
  rw [← IsScalarTower.algebraMap_apply A L Ω, ha, map_mul]
  apply congrArg (· * ι w)
  change (ι (j x)+ι (j x)) * divPow n (ι (j y)) (ι (j y)) -
    (ι (j y)+ι (j y)) * divPow n (ι (j x)) (ι (j x)) = _
  simp only [divPow,geom_sum₂_self,map_pow,map_sub,map_mul,map_natCast,map_ofNat]
  rw [show n-1 = n-2+1 by omega,pow_succ,pow_succ]
  ring

end PowerSum
