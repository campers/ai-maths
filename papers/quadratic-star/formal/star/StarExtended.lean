module

public import StarDiagonal

/-! Write T = u⁻¹. Laurent substitution has precisely the kernel
obtained by contracting the endpoint equations from the open set u ≠ 0.
The image contains the ordinary Rees algebra, and every nonnegative
coefficient satisfies the appropriate ideal power condition. -/

@[expose] public section
noncomputable section
namespace StarExample
open scoped TensorProduct LaurentPolynomial
open LaurentPolynomial

variable (k : Type*) [CommRing k]

local instance : CommRing (B k) := inferInstance
local instance : Algebra k (B k) := inferInstance

abbrev Laurent (k : Type*) [CommRing k] := LaurentPolynomial (B k)

/-- Substitute x, (y-x)T, T⁻¹ in the presentation ring. -/
def extend : F k →+* Laurent k :=
  atPt (C.comp (algebraMap k (B k))) (fun i => C (first k (xbar k i)))
    (fun i => C (diff k i) * T 1) (T (-1))

@[simp] theorem extend_C (a : k) :
    extend k (MvPolynomial.C a) = C (algebraMap k (B k) a) := by simp [extend, atPt]

@[simp] theorem extend_base (i) :
    extend k (base k i) = C (first k (xbar k i)) := at_base ..

@[simp] theorem extend_vel (i) :
    extend k (vel k i) = C (diff k i) * T 1 := at_vel ..

@[simp] theorem extend_scale :
    extend k (scale k) = T (-1) := at_scale ..

theorem extend_second (i : Coord) :
    extend k (shift (base k) (vel k) (scale k) i) = C (second k (xbar k i)) := by
  simp only [shift, map_add, map_mul, extend_base, extend_vel, extend_scale]
  rw [mul_left_comm, ← T_add, neg_add_cancel, T_zero, mul_one, diff, map_sub, add_sub_cancel]

theorem extend_on : endpoints k ≤ RingHom.ker (extend k) := by
  rw [on_iff, ← map_shift]
  simp only [extend_base, extend_second]
  exact ⟨(xbar_on k).map (C.comp (first k).toRingHom),
    (xbar_on k).map (C.comp (second k).toRingHom)⟩

variable {k}

/-- Universal property over a target where the scale is a unit. -/
theorem extend_factor {R : Type*} [CommRing R] (g : F k →+* R)
    (he : endpoints k ≤ RingHom.ker g) (hu : IsUnit (g (scale k))) :
    ∃ h : Laurent k →+* R, h.comp (extend k) = g := by
  let _ := (g.comp MvPolynomial.C).toAlgebra
  obtain ⟨hp,hq⟩ := (on_iff g).mp he
  let p := pointHom k _ hp
  let q := pointHom k _ hq
  let b : B k →ₐ[k] R := Algebra.TensorProduct.lift p q (fun _ _ => Commute.all _ _)
  have b₁ (i : Coord) : b (first k (xbar k i)) = g (base k i) := by
    change b (xbar k i ⊗ₜ[k] 1) = _
    simp only [b, Algebra.TensorProduct.lift_tmul, map_one, mul_one, p, pointHom_apply]
  have b₂ (i : Coord) :
      b (second k (xbar k i)) = g (base k i) + g (scale k) * g (vel k i) := by
    change b (1 ⊗ₜ[k] xbar k i) = _
    simp only [b, Algebra.TensorProduct.lift_tmul, map_one, one_mul, q, pointHom_apply, shift]
  let h := eval₂ b.toRingHom hu.unit⁻¹
  have ht : h (T 1) = ↑hu.unit⁻¹ := by simp [h]
  have hu' : h (T (-1)) = g (scale k) := by simp [h]
  refine ⟨h, MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)⟩
  · rw [RingHom.comp_apply, extend_C]
    exact (eval₂_C _ _ _).trans (b.commutes a)
  · rw [RingHom.comp_apply]
    cases i with
    | base j =>
      change h (extend k (base k j)) = _
      rw [extend_base]
      exact (eval₂_C _ _ _).trans (b₁ j)
    | vel j =>
      change h (extend k (vel k j)) = g (vel k j)
      rw [extend_vel, map_mul, ht, diff, map_sub, map_sub]
      have hC (a : B k) : h (C a) = b a := eval₂_C _ _ _
      rw [hC, hC, b₂, b₁, add_sub_cancel_left, mul_comm (g (scale k)), mul_assoc,
        show g (scale k) * ↑hu.unit⁻¹ = 1 from Units.mul_inv hu.unit, mul_one]
    | scale =>
      change h (extend k (scale k)) = g (scale k)
      rw [extend_scale, hu']

theorem extend_zero_iff (f : F k) :
    extend k f = 0 ↔ ∃ n : ℕ, (scale k)^n * f ∈ endpoints k := by
  constructor
  · intro h
    let m := Ideal.Quotient.mk (endpoints k)
    let u := m (scale k)
    let R := Localization.Away u
    let g := (algebraMap _ R).comp m
    have he : endpoints k ≤ RingHom.ker g := by
      intro p hp
      rw [RingHom.mem_ker, RingHom.comp_apply, show m p = 0 from
        Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]
    have hu : IsUnit (g (scale k)) := IsLocalization.Away.algebraMap_isUnit u
    obtain ⟨s,hs⟩ := extend_factor g he hu
    have h' : algebraMap _ R (m f) = 0 := by
      change g f = 0
      rw [← hs, RingHom.comp_apply, h, map_zero]
    obtain ⟨⟨_,n,rfl⟩,hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers u) R _).mp h'
    refine ⟨n, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
    rw [map_mul, map_pow]
    exact hn
  · rintro ⟨n,hn⟩
    have h : extend k (scale k ^ n * f) = 0 := extend_on k hn
    rwa [map_mul, map_pow, extend_scale, ((isUnit_T _).pow _).mul_right_eq_zero] at h


section Range

/-- Both copies of A and therefore their tensor product occur in degree zero. -/
theorem constant_mem (b : B k) : C b ∈ (extend k).range := by
  have gen (m : A k →ₐ[k] B k) (h : ∀ i, C (m (xbar k i)) ∈ (extend k).range)
      (x : A k) : C (m x) ∈ (extend k).range := by
    induction x using ring_induction with
    | scal a =>
      rw [m.commutes]
      exact ⟨MvPolynomial.C a, extend_C k a⟩
    | add a b ha hb =>
      rw [map_add, map_add]
      exact (extend k).range.add_mem ha hb
    | mul a i ha =>
      rw [map_mul, map_mul]
      exact (extend k).range.mul_mem ha (h i)
  induction b using TensorProduct.inductionOn with
  | add a b ha hb =>
    rw [map_add]
    exact (extend k).range.add_mem ha hb
  | tmul x y =>
    have h : x ⊗ₜ[k] y = first k x * second k y := by
      rw [first,second,Algebra.TensorProduct.includeLeft_apply,
        Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, one_mul]
    rw [h, map_mul]
    exact (extend k).range.mul_mem
      (gen (first k) (fun i => ⟨base k i, extend_base k i⟩) _)
      (gen (second k) (fun i =>
        ⟨shift (base k) (vel k) (scale k) i, extend_second k i⟩) _)

theorem linear_mem {b : B k} (hb : b ∈ diagonal k) :
    C b * T 1 ∈ (extend k).range := by
  rw [← differences_generate] at hb
  induction hb using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact ⟨vel k i, extend_vel k i⟩
  | zero => rw [map_zero, zero_mul]; exact (extend k).range.zero_mem
  | add a b _ _ ha hb =>
    rw [map_add, add_mul]
    exact (extend k).range.add_mem ha hb
  | smul a b _ hb =>
    rw [smul_eq_mul, map_mul, mul_assoc]
    exact (extend k).range.mul_mem (constant_mem a) hb

theorem rees_mem (p : reesAlgebra (diagonal k)) :
    Polynomial.toLaurent p.val ∈ (extend k).range := by
  obtain ⟨p,h⟩ := p
  change Polynomial.toLaurent p ∈ _
  rw [← adjoin_monomial_eq_reesAlgebra] at h
  induction h using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a,ha,rfl⟩ := hx
    change Polynomial.toLaurent (Polynomial.monomial 1 a) ∈ _
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.toLaurent_C_mul_X_pow]
    simpa only [Nat.cast_one] using linear_mem ha
  | algebraMap r =>
    change Polynomial.toLaurent (Polynomial.C r) ∈ _
    rw [Polynomial.toLaurent_C]
    exact constant_mem r
  | add x y _ _ hx hy =>
    rw [map_add]
    exact (extend k).range.add_mem hx hy
  | mul x y _ _ hx hy =>
    rw [map_mul]
    exact (extend k).range.mul_mem hx hy

end Range

section Coefficients

/-- Negative powers of T are allowed. Nonnegative powers obey the Rees condition. -/
theorem extend_coeff (f : F k) (n : ℕ) :
    (extend k f).coeff (n : ℤ) ∈ diagonal k ^ n := by
  induction f using MvPolynomial.induction_on generalizing n with
  | C r =>
    by_cases hn : n = 0
    · simp [hn]
    · rw [extend_C, C_apply, ite_eq_right (by omega)]
      exact Ideal.zero_mem _
  | add f g hf hg =>
    rw [map_add, AddMonoidAlgebra.coeff_add, add_apply]
    exact Ideal.add_mem _ (hf n) (hg n)
  | mul_X f i hf =>
    rw [map_mul]
    cases i with
    | base j =>
      rw [show MvPolynomial.X (.base j) = base k j from rfl, extend_base, ← single_eq_C,
        AddMonoidAlgebra.coeff_mul_single_apply, neg_zero, add_zero, mul_comm]
      exact Ideal.mul_mem_left _ _ (hf n)
    | vel j =>
      rw [show MvPolynomial.X (.vel j) = vel k j from rfl, extend_vel,
        ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_mul_single_apply]
      cases n with
      | zero => simp
      | succ m =>
        rw [Nat.cast_succ, add_neg_cancel_right, pow_succ]
        exact Ideal.mul_mem_mul (hf m) (diff_mem k j)
    | scale =>
      rw [show MvPolynomial.X .scale = scale k from rfl, extend_scale, T,
        AddMonoidAlgebra.coeff_mul_single_apply, neg_neg, mul_one, ← Nat.cast_succ]
      exact Ideal.pow_le_pow_right (Nat.le_succ _) (hf (n + 1))

theorem laurent_coeff {R : Type*} [CommRing R] (p : Polynomial R) (n : ℕ) :
    (Polynomial.toLaurent p).coeff (n : ℤ) = p.coeff n := by
  rw [coeff_toLaurent]
  exact Finsupp.mapDomain_apply' Set.univ p.coeff (Set.subset_univ _)
    Nat.castEmbedding.injective.injOn (Set.mem_univ n)

end Coefficients

end StarExample
