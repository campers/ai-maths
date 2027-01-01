module

public import TorsionDivisors

@[expose] public section

open Finset Polynomial
open scoped Classical
noncomputable section
namespace TorsionCount

variable {F : Type*} [Field F] [CharZero F] {n : ℕ} {s : Finset F}

/-- The lower bound for a stable set in an arbitrary normal extension of ℚ.
A different pair may witness each of the exact prime-power factors. -/
theorem stable_lower [Normal ℚ F] (hs : ∀ g : F ≃ₐ[ℚ] F, ∀ x ∈ s, g x ∈ s)
    (hn : 1 < n) (hd : n ∣ torsionOrder s) : cost n ≤ s.card := by
  refine max_le (torsion_pair hn hd) ?_
  let : ∀ i, NeZero (factor n i) := fun i ↦ ⟨(factor_prime_power i).ne_zero⟩
  have hpair := fun i : primes n ↦ prime_power_of_lcm (factor_prime_power i)
    ((factor_dvd i).trans hd)
  choose x hx y hy h0 hy0 l hz using hpair
  have hw : ∀ i, Witness (character hz) s i := by
    intro i
    refine ⟨x i,hx i,y i,hy i,l i,_,h0 i,?_,hz i,character_acts hz i⟩
    rw [← mul_pow, div_mul_cancel₀ _ (hy0 i)]
  have h := stabilizer_count (character hz) s hs (factor_coprime n) factor_prime_power
    factor_large hw
  rw [MonoidHom.range_eq_top_of_surjective _ (character_onto hz (factor_coprime n)),
    Subgroup.index_top, one_mul, ← weight_eq] at h
  exact h

lemma mem_nonzeroRoots {P : ℚ[X]} (hp : P ≠ 0) {x : F} :
    x ∈ nonzeroRoots P F ↔ x ≠ 0 ∧ (P.map (algebraMap ℚ F)).IsRoot x := by
  rw [nonzeroRoots, mem_erase, Multiset.mem_toFinset, mem_roots (Polynomial.map_ne_zero hp)]

lemma stable_roots (F : Type*) [Field F] [CharZero F] {P : ℚ[X]} (hp : P ≠ 0)
    (g : F ≃ₐ[ℚ] F) (x : F) (hx : x ∈ nonzeroRoots P F) : g x ∈ nonzeroRoots P F := by
  rw [mem_nonzeroRoots hp] at hx ⊢
  refine ⟨(_root_.map_ne_zero g).mpr hx.1, ?_⟩
  have he : aeval x P = 0 := (eval_map_algebraMap P x).symm.trans hx.2
  rw [IsRoot.def, eval_map_algebraMap, aeval_algHom_apply g, he, map_zero]

lemma roots_le_degree (F : Type*) [Field F] [CharZero F] (P : ℚ[X]) :
    (nonzeroRoots P F).card ≤ P.natDegree := by
  refine (card_le_card (erase_subset _ _)).trans ?_
  exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_map_le)

theorem polynomial_lower [Normal ℚ F] {P : ℚ[X]} (hp : P ≠ 0) (hn : 1 < n)
    (hd : n ∣ torsionOrder (nonzeroRoots P F)) :
    cost n ≤ (nonzeroRoots P F).card ∧ cost n ≤ P.natDegree := by
  have h := stable_lower (stable_roots F hp) hn hd
  exact ⟨h, h.trans (roots_le_degree F P)⟩

theorem root_count : RootCount := fun _ hn _ hp hd ↦ polynomial_lower hp hn hd

end TorsionCount
