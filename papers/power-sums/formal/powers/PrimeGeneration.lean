module

public import PrimeFinite
public import FourCoprime
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

@[expose] public section

namespace PowerSum
open MvPolynomial
local notation "R" => MvPolynomial (Fin 4) ℂ

/-- The last two coordinates generate the algebra and are integral over the
base containing the constants and the first two coordinates. -/
theorem finite_axes {B A : Type} [CommRing B] [IsDomain B] [CharZero B]
    [CommRing A] [IsDomain A] [Algebra B A] (π : R →+* A) (hp : Function.Surjective π)
    (hc : ∀ c : ℂ, ∃ v : B, algebraMap B A v = π (C c))
    (h0 : ∃ v : B, algebraMap B A v = π (X 0))
    (h1 : ∃ v : B, algebraMap B A v = π (X 1))
    (h2 : IsUnit (2 : B)) (n : ℕ) (hn : 2 < n) (ho : Odd n ∨ 4 ∣ n)
    (hp2 : π (ps 2) = 0) (hpn : π (ps n) = 0) :
    Module.Finite B A ∧ Algebra.adjoin B ({π (X 2), π (X 3)} : Set A) = ⊤ := by
  obtain ⟨a, ha⟩ := h0
  obtain ⟨b, hb⟩ := h1
  let s : Set A := {π (X 2), π (X 3)}
  let T := Algebra.adjoin B s
  have hall : ∀ x : A, x ∈ T := by
    intro x
    obtain ⟨p, rfl⟩ := hp x
    induction p using MvPolynomial.induction_on with
    | C c =>
      obtain ⟨v, hv⟩ := hc c
      rw [← hv]
      exact T.algebraMap_mem v
    | add p q hp hq =>
      rw [map_add]
      exact T.add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul]
      apply T.mul_mem hp
      obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      · rw [← ha]
        exact T.algebraMap_mem a
      · rw [← hb]
        exact T.algebraMap_mem b
      · exact Algebra.subset_adjoin (Set.mem_insert _ _)
      · exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)
  have hsum (m : ℕ) (h : π (ps m) = 0) :
      π (X 2) ^ m + π (X 3) ^ m = algebraMap B A (-(a ^ m + b ^ m)) := by
    simp only [ps, Fin.sum_univ_four, map_add, map_pow] at h
    rw [map_neg, map_add, map_pow, map_pow, ha, hb]
    exact eq_neg_of_add_eq_zero_left (by rw [add_comm, ← add_assoc]; exact h)
  have hint : ∀ x ∈ s, IsIntegral B x := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact integral_pair h2 n hn ho _ _ _ _ (hsum 2 hp2) (hsum n hpn)
    · obtain rfl := Set.mem_singleton_iff.mp hx
      exact integral_pair h2 n hn ho _ _ _ _ (by rw [add_comm]; exact hsum 2 hp2)
        (by rw [add_comm]; exact hsum n hpn)
  have : Module.Finite B T := Algebra.finite_adjoin_of_finite_of_isIntegral
    ((Set.finite_singleton _).insert _) hint
  exact ⟨Module.Finite.of_surjective T.val.toLinearMap (fun x => ⟨⟨x, hall x⟩, rfl⟩),
    le_antisymm le_top (fun x _ => hall x)⟩

end PowerSum
