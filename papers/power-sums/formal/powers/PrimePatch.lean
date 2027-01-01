module

public import FourCoprime
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

noncomputable section
namespace PowerSum
open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra
local notation "R" => MvPolynomial (Fin 4) ℂ

/-- Split a common divisor of the rectangular array of products into
one divisor common to each family. No finiteness assumption is needed. -/
private theorem factor_products {ι κ : Type} (G : R) (f : ι → R) (g : κ → R)
    (h : ∀ i j, G ∣ f i * g j) :
    ∃ A B : R, G = A * B ∧ (∀ i, A ∣ f i) ∧ (∀ j, B ∣ g j) := by
  induction G using UniqueFactorizationMonoid.induction_on_prime generalizing f g with
  | h₁ =>
    by_cases hf : ∀ i, (0 : R) ∣ f i
    · exact ⟨0, 1, (zero_mul _).symm, hf, fun _ => one_dvd _⟩
    push Not at hf
    obtain ⟨i, hi⟩ := hf
    refine ⟨1, 0, (one_mul _).symm, fun _ => one_dvd _, fun j => ?_⟩
    exact zero_dvd_iff.mpr ((mul_eq_zero.mp (zero_dvd_iff.mp (h i j))).resolve_left
      (mt zero_dvd_iff.mpr hi))
  | h₂ a ha =>
    exact ⟨a, 1, (mul_one _).symm, fun _ => ha.dvd, fun _ => one_dvd _⟩
  | h₃ a p _ hp ih =>
    by_cases hf : ∀ i, p ∣ f i
    · choose F hF using hf
      obtain ⟨A, B, e, hA, hB⟩ := ih F g (fun i j => by
        have hij := h i j
        rwa [hF, mul_assoc, mul_dvd_mul_iff_left hp.ne_zero] at hij)
      exact ⟨p * A, B, by rw [e, mul_assoc],
        fun i => by rw [hF]; exact mul_dvd_mul_left _ (hA i), hB⟩
    push Not at hf
    obtain ⟨i, hi⟩ := hf
    have hg : ∀ j, p ∣ g j := fun j =>
      (hp.dvd_or_dvd ((dvd_mul_right p a).trans (h i j))).resolve_left hi
    choose H hH using hg
    obtain ⟨A, B, e, hA, hB⟩ := ih f H (fun k j => by
      have hkj := h k j
      rwa [hH, mul_left_comm (f k), mul_dvd_mul_iff_left hp.ne_zero] at hkj)
    exact ⟨A, p * B, by rw [e, mul_left_comm], hA,
      fun j => by rw [hH]; exact mul_dvd_mul_left _ (hB j)⟩

private def line (z : ℂ) : R := X 0 + C z * X 1

/-- For `z² = -1` this map takes values on the quadric. On the quadric
it simply scales all four coordinates by the same linear form. -/
private def cone (z : ℂ) : R →ₐ[ℂ] R :=
  let t : R := C ((2 : ℂ)⁻¹)
  aeval fun i => line z * X i - ![t, C z * t, 0, 0] i * ps 2

private theorem cone_quad (z : ℂ) (hz : z ^ 2 = -1) : cone z (ps 2) = 0 := by
  let t : R := C ((2 : ℂ)⁻¹)
  have ht : 2 * t = 1 := by
    simpa only [t, map_mul, map_one, map_ofNat] using
      congrArg (C : ℂ →+* R) (show 2 * (2 : ℂ)⁻¹ = 1 by norm_num)
  have hw : (C z : R) ^ 2 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hq : (ps 2 : R) = X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 + X 3 ^ 2 := by
    rw [ps, Fin.sum_univ_four]
  rw [hq, map_add, map_add, map_add]
  simp only [cone, map_pow, aeval_X]
  change (line z * X 0 - t * ps 2) ^ 2 + (line z * X 1 - C z * t * ps 2) ^ 2 +
    (line z * X 2 - 0 * ps 2) ^ 2 + (line z * X 3 - 0 * ps 2) ^ 2 = 0
  calc
    _ = (line z) ^ 2 * (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 + X 3 ^ 2) -
        (2 * t) * line z * (X 0 + C z * X 1) * ps 2 +
        ((C z) ^ 2 + 1) * (t * ps 2) ^ 2 := by ring
    _ = 0 := by rw [← hq, ht, hw, line]; ring

private theorem cone_dvd (z : ℂ) {p : R} {d : ℕ} (hp : p.IsHomogeneous d) :
    ps 2 ∣ cone z p - (line z) ^ d * p := by
  let Q : Ideal R := Ideal.span {ps 2}
  let π := Ideal.Quotient.mk Q
  let σ : R →ₐ[ℂ] R := aeval fun i => line z * X i
  have he : π.comp (cone z).toRingHom = π.comp σ.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [σ, cone]
    intro i
    have hq : π (ps 2) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Set.mem_singleton _))
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, σ,
      cone, aeval_X, map_sub, map_mul, hq, mul_zero, sub_zero]
  have hσ : σ p = line z ^ d * p := by
    change aeval (fun i => line z * X i) p = line z ^ d * p
    conv_rhs => arg 2; rw [← aeval_X_left_apply p]
    simp only [aeval_def, eval₂_eq, Finset.mul_sum, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum]
    congr! 1 with x hx
    rw [hp.degree_eq_sum_deg_support hx, mul_left_comm]
  rw [← hσ, ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
  exact DFunLike.congr_fun he p

private theorem ps_homogeneous (d : ℕ) : (ps d : R).IsHomogeneous d := by
  apply IsHomogeneous.sum
  intro i _
  simpa using (isHomogeneous_X ℂ i).pow d

private theorem cone_mem (z : ℂ) (n : ℕ) :
    cone z (ps n) ∈ Ideal.span {ps 2, ps n} := by
  obtain ⟨r, hr⟩ := cone_dvd z (ps_homogeneous n)
  exact Ideal.mem_span_pair.mpr ⟨r, line z ^ n, by rw [mul_comm r, ← hr, sub_add_cancel]⟩

/-- Clear the powers of the linear form for a finite generating set.
Each homogeneous component is handled with its own exponent. -/
private theorem cone_transfer (z : ℂ) (n : ℕ) (J : Ideal R)
    (hJ : J.IsHomogeneous (homogeneousSubmodule (Fin 4) ℂ)) (B : R)
    (hd : ∀ p ∈ J, cone z (ps n) ∣ B * cone z p) :
    ∃ m : ℕ, ∀ p ∈ J, (line z ^ m * B) * p ∈ Ideal.span {ps 2, ps n} := by
  let I : Ideal R := Ideal.span {ps 2, ps n}
  have hq : (ps 2 : R) ∈ I := Ideal.subset_span (by simp)
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian J
  let m := s.sup totalDegree
  refine ⟨m, ?_⟩
  suffices h : J ≤ I.colon {line z ^ m * B} by
    intro p hp
    rw [mul_comm]
    exact Submodule.mem_colon_singleton.mp (h hp)
  rw [← hs]
  refine Submodule.span_le.mpr fun p hp => Submodule.mem_colon_singleton.mpr ?_
  change p * (line z ^ m * B) ∈ I
  have hpJ : p ∈ J := hs ▸ Submodule.subset_span hp
  rw [← sum_homogeneousComponent p, Finset.sum_mul]
  refine I.sum_mem fun d hd' => ?_
  let c := homogeneousComponent d p
  have hdm : d ≤ m :=
    (Nat.le_of_lt_succ (Finset.mem_range.mp hd')).trans (Finset.le_sup (f := totalDegree) hp)
  have hcm : B * cone z c ∈ I :=
    I.mem_of_dvd (hd c (homogeneousComponent_mem_of_mem hJ hpJ d)) (cone_mem z n)
  have he : cone z c - line z ^ d * c ∈ I :=
    I.mem_of_dvd (cone_dvd z (homogeneousComponent_mem d p)) hq
  convert I.mul_mem_left (line z ^ (m - d)) (I.sub_mem hcm (I.mul_mem_left B he)) using 1
  change c * (line z ^ m * B) = _
  rw [show line z ^ m = line z ^ (m - d) * line z ^ d by rw [← pow_add, Nat.sub_add_cancel hdm]]
  ring

private def tangent (i j : Fin 4) (p : R) : R :=
  X i * pderiv j p - X j * pderiv i p

private theorem tangent_mul (i j : Fin 4) (p q : R) :
    tangent i j (p * q) = tangent i j p * q + p * tangent i j q := by
  simp only [tangent, pderiv_mul]
  ring

private theorem tangent_sub (i j : Fin 4) (p q : R) :
    tangent i j (p - q) = tangent i j p - tangent i j q := by
  simp only [tangent, map_sub]
  ring

private theorem tangent_ps (n : ℕ) (hn : 2 ≤ n) (i j : Fin 4) :
    tangent i j (ps n) = (n : R) * (X i * X j * (X j ^ (n - 2) - X i ^ (n - 2))) := by
  have hd (k : Fin 4) : pderiv k (ps n : R) = (n : R) * X k ^ (n - 1) := by
    simp [ps, Pi.single_apply, mul_ite]
  rw [tangent, hd, hd, show n - 1 = (n - 2) + 1 by omega, pow_succ, pow_succ]
  ring

private theorem tangent_cone (z : ℂ) (n : ℕ) (i j : Fin 4) :
    tangent i j (cone z (ps n)) - line z ^ n * tangent i j (ps n) ∈
      Ideal.span {ps 2, ps n} := by
  obtain ⟨r, hr⟩ := cone_dvd z (ps_homogeneous n)
  have hd := congrArg (tangent i j) hr
  have hq : tangent i j (ps 2) = 0 := by rw [tangent_ps 2 le_rfl]; simp
  rw [tangent_sub, tangent_mul, tangent_mul, hq, zero_mul, zero_add] at hd
  refine Ideal.mem_span_pair.mpr ⟨tangent i j r, tangent i j (line z ^ n), ?_⟩
  rw [mul_comm (tangent i j r), ← hd]
  ring

private theorem tangent_factor (i j : Fin 4) (u A B : R) (a b : ℕ) (I : Ideal R)
    (hA : u ^ a * A ∈ I) (hB : u ^ b * B ∈ I) :
    u ^ (a + b) * tangent i j (A * B) ∈ I := by
  rw [tangent_mul, pow_add]
  convert I.add_mem (I.mul_mem_left (u ^ a * tangent i j A) hB)
    (I.mul_mem_left (u ^ b * tangent i j B) hA) using 1
  ring

/-- On the patch where the indicated linear form is nonzero, every Jacobian
minor vanishes modulo the sum of two mutually residual homogeneous ideals. -/
theorem patch_minors (n : ℕ) (hn : 2 < n) (z : ℂ) (hz : z ^ 2 = -1) (J K : Ideal R)
    (hJ : J.IsHomogeneous (homogeneousSubmodule (Fin 4) ℂ))
    (hK : K.IsHomogeneous (homogeneousSubmodule (Fin 4) ℂ))
    (hJK : ∀ p, p ∈ J ↔ ∀ q ∈ K, p * q ∈ Ideal.span {ps 2, ps n})
    (hKJ : ∀ p, p ∈ K ↔ ∀ q ∈ J, p * q ∈ Ideal.span {ps 2, ps n})
    (i j : Fin 4) :
    ∃ m : ℕ, (X 0 + C z * X 1) ^ m * (X i * X j * (X j ^ (n - 2) - X i ^ (n - 2))) ∈ J ⊔ K := by
  let I : Ideal R := Ideal.span {ps 2, ps n}
  let L : Ideal R := J ⊔ K
  have hIL : I ≤ L := fun p hp => Ideal.mem_sup_left
    ((hJK p).mpr (fun q _ => I.mul_mem_right q hp))
  have hd (p : J) (q : K) : cone z (ps n) ∣ cone z p.val * cone z q.val := by
    obtain ⟨a, b, he⟩ := Ideal.mem_span_pair.mp ((hJK _).mp p.property q.val q.property)
    rw [← map_mul, ← he, map_add, map_mul, cone_quad z hz, mul_zero, zero_add, map_mul]
    exact dvd_mul_left _ _
  obtain ⟨A, B, hG, hA, hB⟩ := factor_products (cone z (ps n))
    (fun p : J => cone z p.val) (fun q : K => cone z q.val) hd
  obtain ⟨a, ha⟩ := cone_transfer z n K hK A fun p hp => by
    rw [hG]
    exact mul_dvd_mul_left _ (hB ⟨p, hp⟩)
  obtain ⟨b, hb⟩ := cone_transfer z n J hJ B fun p hp => by
    rw [hG, mul_comm A]
    exact mul_dvd_mul_left _ (hA ⟨p, hp⟩)
  have hT := tangent_factor i j (line z) A B a b L
    (Ideal.mem_sup_left ((hJK _).mpr ha)) (Ideal.mem_sup_right ((hKJ _).mpr hb))
  rw [← hG] at hT
  have hM := L.sub_mem hT (L.mul_mem_left (line z ^ (a + b)) (hIL (tangent_cone z n i j)))
  rw [← mul_sub, sub_sub_cancel, ← mul_assoc, ← pow_add, tangent_ps n hn.le,
    mul_left_comm _ (n : R)] at hM
  have hu : IsUnit (n : R) := by
    have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr hn').map
      (C : ℂ →+* R)
  exact ⟨a + b + n, (L.unit_mul_mem_iff_mem hu).mp hM⟩

end PowerSum
