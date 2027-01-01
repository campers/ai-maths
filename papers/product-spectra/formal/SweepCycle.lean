module

public import SweepOrbit

/-! Selecting the binomial extension by an elementary order test. -/

public section
namespace Sumsets.Spectra.IntegerFamily.Certificates
open Polynomial

@[expose] def cycleTest (d p g : ℕ) : Bool :=
  let w := g^((p-1)/d)
  decide (0 < d ∧ d*((p-1)/d) = p-1 ∧ 0 < g ∧ g < p ∧ w^d%p = 1) &&
    (List.range d).all (fun j => j == 0 || w^j%p != 1)

variable {d p g : ℕ} [hP : Fact p.Prime] {K : Type*} [Field K] [CharP K p]

theorem rotations [IsAlgClosed K] (ht : cycleTest d p g) :
    ∃ (y ζ : K), y^d = (g:K) ∧ y ≠ 0 ∧ IsPrimitiveRoot ζ d ∧
      frobenius K p y = ζ*y ∧ frobenius K p ζ = ζ := by
  rw [cycleTest,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ht
  obtain ⟨⟨hd,he,hg,hl,ho⟩,ht⟩ := ht
  have hp := hP.out
  let w := g^((p-1)/d)
  have hr (j : ℕ) : (w:K)^j = 1 ↔ w^j%p = 1 := by
    rw [← Nat.cast_pow,← Nat.cast_one (R:=K),CharP.natCast_eq_natCast K p]
    exact Iff.of_eq (congrArg (fun v => w^j%p = v) (Nat.mod_eq_of_lt hp.one_lt))
  have hu : IsPrimitiveRoot (w:K) d := by
    refine IsPrimitiveRoot.mk_of_lt _ hd ((hr d).mpr ho) ?_
    intro j hj hj' hs
    have hh := ht j (List.mem_range.mpr hj')
    change (j == 0 || w^j%p != 1) = true at hh
    simp [hj.ne',(hr j).mp hs] at hh
  have hn : (g:K) ≠ 0 := fun h =>
    hl.not_ge (Nat.le_of_dvd hg ((CharP.cast_eq_zero_iff K p g).mp h))
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (g:K) hd
  refine ⟨y,w,hy,?_,hu,?_,map_natCast _ _⟩
  · intro h
    rw [h,zero_pow hd.ne'] at hy
    exact hn hy.symm
  change y^p = (↑(g^((p-1)/d)) : K)*y
  rw [Nat.cast_pow,← hy,← pow_mul,he,← pow_succ,Nat.sub_add_cancel hp.pos]

theorem frobenius_fixed {R : Type*} [Semiring R] [Subsingleton (R →+* K)] (f : R →+* K)
    (P : R[X]) : (P.map f).map (frobenius K p) = P.map f := by
  rw [map_map,Subsingleton.elim ((frobenius K p).comp f) f]

end Sumsets.Spectra.IntegerFamily.Certificates
