module

public import FourRelations
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic

@[expose] public section

namespace PowerSum

variable {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]

/-- Test the third element using regular triples inside primes. The argument
uses an associated prime and elementary syzygies for the first two terms. -/
theorem three_of_primes (p q r : R) (hp : Two p q)
    (H : ∀ J : Ideal R, J.IsPrime → p ∈ J → q ∈ J → r ∈ J →
      ∃ u v w, u ∈ J ∧ v ∈ J ∧ w ∈ J ∧ Three u v w) :
    Three p q r := by
  refine ⟨hp, fun z hz => ?_⟩
  let I : Ideal R := Ideal.span {p, q}
  let f := Ideal.Quotient.mk I
  have hcol (x y : R) :
      x ∈ (⊥ : Submodule R (R ⧸ I)).colon {f y} ↔ x * y ∈ I := by
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
    change f x * f y = 0 ↔ _
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  by_contra h
  have hne : f z ≠ 0 := fun he => h (Ideal.Quotient.eq_zero_iff_mem.mp he)
  obtain ⟨J, hJ, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing R _ hne
  have hleI : I ≤ J := fun _ ht => hle ((hcol _ z).mpr (I.mul_mem_right _ ht))
  obtain ⟨u,v,w,hu,hv,hw,hreg⟩ := H J hJ.isPrime
    (hleI (Ideal.subset_span (by simp))) (hleI (Ideal.subset_span (by simp)))
    (hle ((hcol r z).mpr hz))
  obtain ⟨_, y, he⟩ := isAssociatedPrime_iff.mp hJ
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective y
  have aux (s : R) (hs : s ∈ J) : s * t ∈ I :=
    (hcol s t).mp (he ▸ hs)
  have ht : t ∈ I := three_cancel p q u v w t hp hreg (aux u hu) (aux v hv) (aux w hw)
  have ho : (1 : R) ∈ J := by
    rw [he]
    exact (hcol 1 t).mpr (by rwa [one_mul])
  exact hJ.isPrime.one_notMem ho

end PowerSum
