module

public import CycleCost
public import Mathlib.Algebra.GCDMonoid.FinsetLemmas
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

open Equiv.Perm

/-- The least support size is the sum of the exact prime powers. -/
theorem permutation_iff {m d : ℕ} (hm : 0 < m) :
    (∃ σ : Equiv.Perm (Fin d), orderOf σ = m) ↔ expense false m ≤ d := by
  rw [cycleCost_eq,Nat.cast_le]
  constructor
  · rintro ⟨σ,rfl⟩
    obtain ⟨h,h'⟩ := (exists_with_cycleType_iff (Fin d)).mp (show ∃ τ, τ.cycleType = σ.cycleType
      from ⟨σ,rfl⟩)
    rw [Fintype.card_fin] at h
    rw [← lcm_cycleType σ]
    exact (cycleCost_bound h').2.trans h
  intro h
  let f := fun p => p ^ m.factorization p
  let L := Multiset.map f m.primeFactors.val
  have hs : L.sum ≤ Fintype.card (Fin d) := by
    rw [Fintype.card_fin]
    exact h
  have hl : ∀ a ∈ L, 2 ≤ a := by
    intro a ha
    obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.mp ha
    exact power_ge_two hp
  obtain ⟨σ,hσ⟩ := (exists_with_cycleType_iff (Fin d)).mpr ⟨hs,hl⟩
  have hc : (↑m.primeFactors : Set ℕ).Pairwise (Function.onFun Nat.Coprime f) := by
    intro p hp q hq he
    exact Nat.Coprime.pow _ _ ((Nat.coprime_primes
      (Nat.mem_primeFactors.mp hp).1 (Nat.mem_primeFactors.mp hq).1).mpr he)
  refine ⟨σ,?_⟩
  rw [← lcm_cycleType σ,hσ]
  exact (Finset.lcm_eq_prod hc).trans (Nat.prod_primeFactors_pow_factorization hm.ne').symm

end MaxOrder.Packing
