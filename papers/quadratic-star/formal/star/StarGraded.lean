module

public import StarExtended

/-! The canonical map to the associated graded ring of the diagonal.
We model gr_D B as Rees(D) / D Rees(D). The coefficient test below
identifies its degree n with Dⁿ modulo Dⁿ⁺¹. -/

@[expose] public section
noncomputable section
namespace StarExample
open scoped LaurentPolynomial
open LaurentPolynomial

variable (k : Type*) [CommRing k]

local instance : CommRing (B k) := inferInstance
local instance : Algebra k (B k) := inferInstance

abbrev Rees (k : Type*) [CommRing k] := ↥(reesAlgebra (diagonal k))
abbrev special (k : Type*) [CommRing k] := (diagonal k).map (algebraMap (B k) (Rees k))
abbrev G (k : Type*) [CommRing k] := Rees k ⧸ special k

local instance : CommRing (Rees k) := inferInstance
local instance : CommRing (G k) := inferInstance

def rc : B k →+* Rees k := algebraMap (B k) (Rees k)

def rv (b : B k) (hb : b ∈ diagonal k) : Rees k :=
  ⟨Polynomial.monomial 1 b, reesAlgebra.monomial_mem.mpr (by rwa [pow_one])⟩

def raw : F k →+* Rees k :=
  atPt ((rc k).comp (algebraMap k (B k))) (fun i => rc k (first k (xbar k i)))
    (fun i => rv k (diff k i) (diff_mem k i)) 0

def project : Rees k →+* G k := Ideal.Quotient.mk (special k)
def gammaMap : F k →+* G k := (project k).comp (raw k)

def embedRees : Rees k →+* Laurent k :=
  Polynomial.toLaurent.comp (reesAlgebra (diagonal k)).val.toRingHom

@[simp] theorem embed_const (b : B k) : embedRees k (rc k b) = C b :=
  Polynomial.toLaurent_C b

@[simp] theorem embed_linear (b : B k) (hb : b ∈ diagonal k) :
    embedRees k (rv k b hb) = C b * T 1 := by
  change Polynomial.toLaurent (Polynomial.monomial 1 b) = _
  rw [← Polynomial.C_mul_X_pow_eq_monomial, pow_one, map_mul,
    Polynomial.toLaurent_C, Polynomial.toLaurent_X]

theorem special_iff (p : Rees k) :
    p ∈ special k ↔ ∀ n, p.val.coeff n ∈ diagonal k ^ (n + 1) :=
  mem_map_algebraMap_reesAlgebra_iff p

/-- The special-fiber ideal is exactly the part of the Rees algebra
that can be multiplied by T while remaining in the Laurent image. -/
theorem special_iff_range (p : Rees k) :
    p ∈ special k ↔ T 1 * embedRees k p ∈ (extend k).range := by
  rw [special_iff]
  constructor
  · intro h
    have hx : Polynomial.X * p.val ∈ reesAlgebra (diagonal k) := by
      rw [mem_reesAlgebra_iff]
      intro n
      cases n with
      | zero => simp
      | succ n => rw [Polynomial.coeff_X_mul]; exact h n
    have hr := rees_mem (k := k) ⟨_,hx⟩
    change Polynomial.toLaurent (Polynomial.X * p.val) ∈ _ at hr
    rw [map_mul, Polynomial.toLaurent_X] at hr
    exact hr
  · rintro ⟨f,hf⟩ n
    have h := extend_coeff f (n+1)
    rw [hf] at h
    change (T 1 * Polynomial.toLaurent p.val).coeff _ ∈ _ at h
    rw [← Polynomial.toLaurent_X, ← map_mul, laurent_coeff, Polynomial.coeff_X_mul] at h
    exact h

/-- Setting the scale to zero differs from the Laurent substitution by
a multiple of T⁻¹ inside the Laurent image. -/
theorem shift_mem (f : F k) :
    T 1 * (extend k f - embedRees k (raw k f)) ∈ (extend k).range := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    have h : raw k (MvPolynomial.C a) = rc k (algebraMap k (B k) a) :=
      MvPolynomial.eval₂Hom_C ..
    rw [extend_C, h, embed_const, sub_self, mul_zero]
    exact (extend k).range.zero_mem
  | add f g hf hg =>
    rw [map_add, map_add, map_add, add_sub_add_comm, mul_add]
    exact (extend k).range.add_mem hf hg
  | mul_X f i hf =>
    rw [map_mul, map_mul, map_mul]
    have mul (i : Index) (h : embedRees k (raw k (MvPolynomial.X i)) = extend k (MvPolynomial.X i)) :
        T 1 * (extend k f * extend k (MvPolynomial.X i) -
          embedRees k (raw k f) * embedRees k (raw k (MvPolynomial.X i))) ∈ (extend k).range := by
      rw [h, ← sub_mul, ← mul_assoc]
      exact (extend k).range.mul_mem hf ⟨_,rfl⟩
    cases i with
    | base j =>
      apply mul
      rw [show MvPolynomial.X (.base j) = base k j from rfl, extend_base,
        show raw k (base k j) = rc k (first k (xbar k j)) from at_base .., embed_const]
    | vel j =>
      apply mul
      rw [show MvPolynomial.X (.vel j) = vel k j from rfl, extend_vel,
        show raw k (vel k j) = rv k _ (diff_mem k j) from at_vel .., embed_linear]
    | scale =>
      rw [show MvPolynomial.X .scale = scale k from rfl, extend_scale,
        show raw k (scale k) = 0 from at_scale .., map_zero, mul_zero, sub_zero,
        mul_left_comm, ← T_add, add_neg_cancel, T_zero, mul_one]
      exact ⟨_,rfl⟩


theorem gamma_surjective : Function.Surjective (gammaMap k) := by
  intro x
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨f,h⟩ := rees_mem p
  refine ⟨f,?_⟩
  change Ideal.Quotient.mk (special k) (raw k f) = _
  rw [eq_comm, Ideal.Quotient.eq, special_iff_range, map_sub]
  change extend k f = embedRees k p at h
  rw [← h]
  exact shift_mem k f

theorem gamma_zero_iff (f : F k) :
    gammaMap k f = 0 ↔ T 1 * extend k f ∈ (extend k).range := by
  change Ideal.Quotient.mk (special k) (raw k f) = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, special_iff_range]
  have h := shift_mem k f
  rw [mul_sub] at h
  constructor
  · intro hp
    simpa only [sub_add_cancel] using (extend k).range.add_mem h hp
  · intro hp
    simpa only [sub_sub_cancel] using (extend k).range.sub_mem hp h

/-- The contraction and specialization agree with the kernel of the
map to the actual associated graded ring of the diagonal. -/
theorem gamma_kernel : RingHom.ker (gammaMap k) = starIdeal k := by
  apply le_antisymm
  · intro f hf
    obtain ⟨g,hg⟩ := (gamma_zero_iff k f).mp (RingHom.mem_ker.mp hf)
    have hz : extend k (f - scale k * g) = 0 := by
      rw [map_sub, map_mul, extend_scale, hg, ← mul_assoc, ← T_add, neg_add_cancel,
        T_zero, one_mul, sub_self]
    obtain ⟨n,hn⟩ := (extend_zero_iff _).mp hz
    have hs : scale k * g ∈ starIdeal k := by
      rw [mul_comm]
      exact (starIdeal k).mul_mem_left _ scale_mem
    simpa only [sub_add_cancel] using (starIdeal k).add_mem (saturate n hn) hs
  · rw [starIdeal, Ideal.span_le, Set.union_subset_iff, Set.singleton_subset_iff]
    constructor
    · rw [SetLike.mem_coe, RingHom.mem_ker, gamma_zero_iff, extend_scale, ← T_add,
        add_neg_cancel, T_zero]
      exact (extend k).range.one_mem
    · intro f hf
      rw [SetLike.mem_coe, RingHom.mem_ker, gamma_zero_iff, (extend_zero_iff f).mpr hf, mul_zero]
      exact (extend k).range.zero_mem

end StarExample
