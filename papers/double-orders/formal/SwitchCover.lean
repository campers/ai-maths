module

public import AvoidThree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section
namespace MaxOrder.Doubles
open Finset Real Packing

open MeasureTheory

def reserve (p : ℕ) : ℝ :=
  if h : p.Prime ∧ 5 ≤ p then (overlap h.1 h.2).choose else 0

theorem reserve_nonneg (p : ℕ) : 0 ≤ reserve p := by
  unfold reserve
  split
  · rename_i h
    exact (Exists.choose_spec (overlap h.1 h.2)).1
  exact le_rfl

theorem finite_reserve {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) {T : ℝ} (ht : 0 ≤ T) :
    volume.real (reduced p T) ≤ (2/3)*T*mass p + reserve p := by
  rw [reserve,dite_eq_left (show p.Prime ∧ 5 ≤ p from ⟨hp,h5⟩)]
  exact (overlap hp h5).choose_spec.2 T ht

def reserveSum (j : ℕ) := ∑ p ∈ Iic (2^j), reserve p

theorem short_primes {j : ℕ} {S : Finset ℕ} {T : ℝ} (ht : 0 ≤ T)
    (hs : ∀ p ∈ S, p.Prime ∧ 5 ≤ p ∧ p ≤ 2^j) :
    ∑ p ∈ S, volume.real (reduced p T) ≤ 62/100*T + reserveSum j := by
  have sub : S ⊆ Iic (2^j) := fun p h => mem_Iic.mpr (hs p h).2.2
  have hres : ∑ p ∈ S, reserve p ≤ reserveSum j :=
    sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => reserve_nonneg _)
  have hm := total_mass (S := S) fun p h => ⟨(hs p h).1,(hs p h).2.1⟩
  calc
    _ ≤ ∑ p ∈ S, ((2/3)*T*mass p + reserve p) :=
      sum_le_sum (fun p h => finite_reserve (hs p h).1 (hs p h).2.1 ht)
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum]
      linarith [mul_le_mul_of_nonneg_left hm ht]

theorem long_primes {j : ℕ} (hj : 7 ≤ j) {S : Finset ℕ} {T : ℝ} (ht : 0 ≤ T)
    (hs : ∀ p ∈ S, p.Prime ∧ 2^j < p ∧ log p ≤ 4*T) :
    ∑ p ∈ S, volume.real (reduced p T) ≤ 17*T*bound j := by
  have hm := tail_mass hj (S := S) fun p h => ⟨(hs p h).1,(hs p h).2.1⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 17*T))
  rw [mul_sum]
  exact sum_le_sum (fun p h => crude (hs p h).1 ht (hs p h).2.2)

def cover (T : ℝ) (S : Finset ℕ) :=
  forbidden 3 T ∪ ⋃ p ∈ S, reduced p T

theorem cover_finite (T : ℝ) (S : Finset ℕ) : volume (cover T S) < ⊤ :=
  measure_union_lt_top (forbidden_finite 3 T)
    (measure_biUnion_lt_top S.finite_toSet (fun p _ => reduced_finite p T))

theorem cover_length {j : ℕ} (hj : 7 ≤ j) {S : Finset ℕ} {T : ℝ} (ht : 0 ≤ T)
    (hs : ∀ p ∈ S, p.Prime ∧ 5 ≤ p ∧ log p ≤ 4*T) :
    volume.real (cover T S) ≤
      (99/100+17*bound j)*T + reserveSum j + 4*width 3 := by
  have hm : ∑ p ∈ S, volume.real (reduced p T) ≤ 62/100*T + reserveSum j + 17*T*bound j := by
    rw [← sum_filter_add_sum_filter_not S (fun p => p ≤ 2^j)]
    apply add_le_add
    · apply short_primes ht
      intro p h
      obtain ⟨hp,h'⟩ := mem_filter.mp h
      exact ⟨(hs p hp).1,(hs p hp).2.1,h'⟩
    apply long_primes hj ht
    intro p h
    obtain ⟨hp,h'⟩ := mem_filter.mp h
    exact ⟨(hs p hp).1,not_le.mp h',(hs p hp).2.2⟩
  rw [cover]
  apply (measureReal_union_le _ _).trans
  have he : volume.real (⋃ p ∈ S, reduced p T) ≤ 62/100*T + reserveSum j + 17*T*bound j :=
    (measureReal_biUnion_finset_le S (fun p => reduced p T)).trans hm
  linarith [forbidden_length Nat.prime_three ht,mul_le_mul_of_nonneg_left third_width.2 ht]

theorem cover_bound {S : Finset ℕ} {T : ℝ} (ht : 0 ≤ T)
    (hs : ∀ p ∈ S, p.Prime ∧ 5 ≤ p ∧ log p ≤ 4*T) :
    volume.real (cover T S) ≤ 995/1000*T + reserveSum 12000 + 4*width 3 := by
  have h : 99/100+17*bound 12000 ≤ 995/1000 := by norm_num [bound]
  have h1 := cover_length (j := 12000) (by decide) ht hs
  linarith [mul_le_mul_of_nonneg_right h ht]

end MaxOrder.Doubles
