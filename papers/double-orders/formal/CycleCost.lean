module

public import Attainment
public import Mathlib.GroupTheory.Perm.Cycle.PossibleTypes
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

def cycleCost (m : ℕ) := ∑ p ∈ m.primeFactors, p ^ m.factorization p

theorem exponent_ne {m p : ℕ} (hp : p ∈ m.primeFactors) : m.factorization p ≠ 0 := by
  exact Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])

theorem power_ge_two {m p : ℕ} (hp : p ∈ m.primeFactors) : 2 ≤ p ^ m.factorization p :=
  (Nat.mem_primeFactors.mp hp).1.two_le.trans (Nat.le_self_pow (exponent_ne hp) p)

theorem cycleCost_eq (m : ℕ) : expense false m = cycleCost m := by
  rw [expense,cycleCost,Nat.cast_sum]
  apply sum_congr rfl
  intro p hp
  simp [charge,exponent_ne hp]

theorem cycleCost_superset (m : ℕ) {S : Finset ℕ} (hs : m.primeFactors ⊆ S) :
    cycleCost m = ∑ p ∈ S, if m.factorization p = 0 then 0 else p ^ m.factorization p := by
  calc
    _ = ∑ p ∈ m.primeFactors, if m.factorization p = 0 then 0 else p ^ m.factorization p :=
      sum_congr rfl (fun _ h => (ite_eq_right (exponent_ne h)).symm)
    _ = _ := by
      apply sum_subset hs
      intro p _ hp
      rw [← Nat.support_factorization,Finsupp.mem_support_iff,not_not] at hp
      exact ite_eq_left hp

theorem cycleCost_lcm {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    cycleCost (a.lcm b) ≤ cycleCost a + cycleCost b := by
  let S := (a.lcm b).primeFactors ∪ (a.primeFactors ∪ b.primeFactors)
  rw [cycleCost_superset _ (S := S) subset_union_left,
    cycleCost_superset _ (S := S) (subset_union_left.trans subset_union_right),
    cycleCost_superset _ (S := S) (subset_union_right.trans subset_union_right),
    ← sum_add_distrib]
  apply sum_le_sum
  intro p _
  rw [Nat.factorization_lcm ha.ne' hb.ne',Finsupp.sup_apply]
  rcases le_total (a.factorization p) (b.factorization p) with h|h
  · rw [sup_eq_right.mpr h]
    exact Nat.le_add_left ..
  rw [sup_eq_left.mpr h]
  exact Nat.le_add_right ..

theorem sum_le_prod_of_large {f : ℕ → ℕ} {S : Finset ℕ} (hf : ∀ p ∈ S, 2 ≤ f p) :
    ∑ p ∈ S, f p ≤ ∏ p ∈ S, f p := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [sum_insert hp,prod_insert hp]
    have hh : ∀ q ∈ s, 2 ≤ f q := fun q h => hf q (mem_insert_of_mem h)
    have hp' := hf p (mem_insert_self p s)
    rcases eq_empty_or_nonempty s with h|⟨q,hq⟩
    · simp [h]
    have hs : 2 ≤ ∑ v ∈ s, f v :=
      (hh q hq).trans (single_le_sum (fun v _ => Nat.zero_le (f v)) hq)
    nlinarith [ih hh]

theorem cycleCost_le {m : ℕ} (hm : 0 < m) : cycleCost m ≤ m :=
  (sum_le_prod_of_large (fun _ hp => power_ge_two hp)).trans_eq
    (Nat.prod_primeFactors_pow_factorization hm.ne').symm

theorem cycleCost_bound {L : Multiset ℕ} (h : ∀ a ∈ L, 2 ≤ a) :
    0 < L.lcm ∧ cycleCost L.lcm ≤ L.sum := by
  induction L using Multiset.induction_on with
  | empty => simp [cycleCost]
  | @cons a L ih =>
    have ha : 0 < a := lt_of_lt_of_le (by decide : 0 < 2) (h a (Multiset.mem_cons_self ..))
    obtain ⟨hb,hb'⟩ := ih (fun b h' => h b (Multiset.mem_cons_of_mem h'))
    rw [Multiset.lcm_cons,Multiset.sum_cons]
    exact ⟨Nat.lcm_pos ha hb,(cycleCost_lcm ha hb).trans (Nat.add_le_add (cycleCost_le ha) hb')⟩

end MaxOrder.Packing
