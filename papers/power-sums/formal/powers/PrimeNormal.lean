module

public import PrimeBase
public import PrimeConductor
public import PrimeCover
public import PrimeGeneration
public import PrimeGlue

@[expose] public section

/-!
# Integral closure of the nonsingular projective cases

Apply the trace lemma to six projections to the affine plane. The
Jacobian minors clear the denominator of an integral fraction. Away
from the vertex the only possible obstructions are phase relations.
At the vertex use the two-coordinate relation from PrimeDepth.
-/

noncomputable section
namespace PowerSum
open MvPolynomial
local notation "R" => MvPolynomial (Fin 4) ℂ
local notation "B" => Polynomial (Polynomial ℂ)
local notation:max "I" n:max => (Ideal.span {ps 2,ps n} : Ideal R)
local notation:max "S" n:max => (R ⧸ I n)

private lemma sum_axes {A : Type} [CommRing A] (π : R →+* A)
    (m : ℕ) (h : π (ps m) = 0) :
    -(π (X 0)^m + π (X 1)^m) = π (X 2)^m + π (X 3)^m := by
  simp only [ps,Fin.sum_univ_four,map_add,map_pow] at h
  linear_combination -h

private lemma jac_clear (n : ℕ) (hn : 2 < n) (ho : Odd n ∨ 4 ∣ n)
    [hI : (I n).IsPrime] (w : FractionRing (S n)) (hw : IsIntegral (S n) w)
    (i j : Fin 4) (hij : i ≠ j) :
    let ρ := (algebraMap (S n) (FractionRing (S n))).comp (Ideal.Quotient.mk (I n))
    ∃ f, ρ f = ρ ((2 * n : R) * (X i * X j * (X j^(n-2) - X i^(n-2)))) * w := by
  intro ρ
  obtain ⟨π,hp,hk,hi,hj⟩ := pair_cover n i j hij
  let : Algebra B (S n) := (π.comp planeMap).toAlgebra
  have : FaithfulSMul B (S n) := by
    apply (faithfulSMul_iff_algebraMap_injective B (S n)).mpr
    rw [RingHom.algebraMap_toAlgebra]
    exact (injective_iff_map_eq_zero _).mpr fun f h =>
      plane_kernel n hn ho f ((hk _).mp h)
  have hc (c : ℂ) : ∃ v : B, algebraMap B (S n) v = π (C c) := by
    refine ⟨Polynomial.C (Polynomial.C c), ?_⟩
    simp [RingHom.algebraMap_toAlgebra,planeMap]
  let a : B := Polynomial.C Polynomial.X
  let b : B := Polynomial.X
  have h0 : algebraMap B (S n) a = π (X 0) := by
    simp [a, RingHom.algebraMap_toAlgebra,planeMap]
  have h1 : algebraMap B (S n) b = π (X 1) := by
    simp [b, RingHom.algebraMap_toAlgebra,planeMap]
  have hu : IsUnit (2:B) := by
    simpa only [map_ofNat] using
      ((isUnit_iff_ne_zero.mpr (two_ne_zero (α := ℂ))).map (algebraMap ℂ B))
  have h2 : π (ps 2) = 0 := (hk _).mpr (Ideal.subset_span (by simp))
  have hnn : π (ps n) = 0 := (hk _).mpr (Ideal.subset_span (by simp))
  obtain ⟨hf,hg⟩ := finite_axes π hp hc ⟨a,h0⟩ ⟨b,h1⟩ hu n hn ho h2 hnn
  let : Module.Finite B (S n) := hf
  have hpower (m : ℕ) (h : π (ps m) = 0) :
      ∃ c : B, algebraMap B (S n) c = π (X 2)^m + π (X 3)^m := by
    refine ⟨-(a^m+b^m), ?_⟩
    simp only [map_neg,map_add,map_pow,h0,h1]
    exact sum_axes π m h
  obtain ⟨u,he⟩ := conductor_minor n hn _ _ hg (hpower _ h2) (hpower _ hnn) w hw
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective u
  refine ⟨f, ?_⟩
  rw [hi,hj] at he
  simp only [ρ, RingHom.comp_apply, map_mul, map_natCast, map_sub, map_pow,
    map_ofNat] at he ⊢
  exact he

private def denom {L : Type} [Field L] (ρ : R →+* L) (w : L) : Ideal R where
  carrier := {t | ∃ f : R, ρ f = ρ t * w}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a+b, by rw [map_add,ha,hb,map_add,add_mul]⟩
  smul_mem' := by
    rintro x y ⟨a,ha⟩
    exact ⟨x*a, by rw [map_mul,ha,smul_eq_mul,map_mul,mul_assoc]⟩

private lemma denom_cancel {L : Type} [Field L] (n : ℕ) (hn : 2 < n)
    (ho : Odd n ∨ 4 ∣ n) (ρ : R →+* L) (hw : ∀ f, ρ f = 0 ↔ f ∈ I n)
    (w : L) (f : R) (h0 : X 0 * f ∈ denom ρ w) (h1 : X 1 * f ∈ denom ρ w) :
    f ∈ denom ρ w := by
  obtain ⟨a,ha⟩ := h0
  obtain ⟨b,hb⟩ := h1
  have h : X 1 * a - X 0 * b ∈ I n := by
    rw [← hw,map_sub,map_mul,map_mul,ha,hb,map_mul,map_mul]
    ring
  obtain ⟨d,hd,_⟩ := lift_xy n hn ho a b h
  have he : ρ (X 0) ≠ 0 := by
    intro he
    exact coord_ne n hn 0 (Ideal.Quotient.eq_zero_iff_mem.mpr ((hw _).mp he))
  refine ⟨d,mul_left_cancel₀ he ?_⟩
  rw [← hw,map_sub,map_mul,sub_eq_zero,ha,map_mul,mul_assoc] at hd
  exact hd.symm

/-- Integral closure when neither two nor three phases can cancel. -/
theorem quadric_normal (n : ℕ) (hn : 2 < n) (ho : Odd n ∨ 4 ∣ n)
    (h3 : ¬3 ∣ n-2) [hI : (I n).IsPrime] : IsIntegrallyClosed (S n) := by
  rw [isIntegrallyClosed_iff (FractionRing (S n))]
  intro w hw
  let ρ := (algebraMap (S n) (FractionRing (S n))).comp (Ideal.Quotient.mk (I n))
  have hρ (f : R) : ρ f = 0 ↔ f ∈ I n := by
    simp only [ρ, RingHom.comp_apply, map_eq_zero_iff _ (IsFractionRing.injective _ _),
      Ideal.Quotient.eq_zero_iff_mem]
  let D := denom ρ w
  have h2 : ps 2 ∈ D :=
    ⟨0, by rw [(hρ (ps 2)).mpr (Ideal.subset_span (by simp)), map_zero, zero_mul]⟩
  have hm (i j : Fin 4) :
      X i * X j * (X j ^ (n-2) - X i ^ (n-2)) ∈ D := by
    by_cases hij : i=j
    · simp [hij]
    have hu : IsUnit (2 * n : R) := by
      have hh : (2 * n : ℂ) ≠ 0 := mul_ne_zero two_ne_zero
        (by exact_mod_cast (show n ≠ 0 by omega))
      simpa only [map_mul,map_natCast,map_ofNat] using
        (isUnit_iff_ne_zero.mpr hh).map (C : ℂ →+* R)
    exact (D.unit_mul_mem_iff_mem hu).mp (jac_clear n hn ho w hw i j hij)
  have h4 : ¬4 ∣ n-2 := by
    rcases ho with ⟨k,hk⟩|h <;> omega
  have hc (i : Fin 4) : ∃ m : ℕ, X i ^ m * 1 ∈ D := by
    simpa using phase_clear (n-2) (by omega) h4 h3 D h2 hm i
  obtain ⟨a,ha⟩ := clear_two D (X 0) (X 1) (denom_cancel n hn ho ρ hρ w) 1 (hc 0) (hc 1)
  refine ⟨Ideal.Quotient.mk (I n) a,?_⟩
  rw [map_one, one_mul] at ha
  exact ha

end PowerSum
