module

public import Room
public import Mathlib.Data.Nat.Factorization.Basic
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

/-- The integer represented by a selection of prime increments. -/
def encoded (S : Finset Lot) := ∏ u ∈ S, u.1

def expense (i : Bool) (m : ℕ) :=
  ∑ p ∈ m.primeFactors, charge i p (m.factorization p)

theorem monotone_cost {p : ℕ} (hp : p.Prime) (i : Bool) :
    Monotone (fun k : ℕ => fee i (p,k)) := by
  refine monotone_nat_of_le_succ (fun k => ?_)
  by_cases he : p = 2
  · subst p
    rcases k with _|k
    · cases i <;> norm_num [fee_at_two,fee,charge]
    rcases k with _|k
    · cases i <;> norm_num [fee,charge]
    rw [fee_high hp i (by omega) (by omega),fee_high hp i (by omega) (by omega)]
    gcongr <;> norm_num [mult]
  have h3 : (3:ℝ) ≤ p := by
    have := hp.two_le
    exact_mod_cast (show 3 ≤ p by omega)
  rcases Nat.eq_zero_or_pos k with h|h
  · subst k
    have h0 : 0 < (p:ℝ) := by linarith
    rw [fee_high (p := p) (k := 0+1) hp i (by decide) (by simp [he])]
    cases i
    · rw [(fee_first hp).1]
      norm_num [mult]
      field_simp
      nlinarith
    rw [(fee_first hp).2,ite_eq_right he]
    norm_num [mult]
    field_simp
    nlinarith
  rw [fee_high hp i h (by simp [he]),fee_high hp i (by omega) (by simp [he])]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by omega))
    (by linarith [(coeff hp i).1])

theorem compress {p : ℕ} {T : Finset Lot} (hp : p.Prime)
    (ht : ∀ u ∈ T, u.1 = p) (i : Bool) :
    charge i p T.card ≤ ∑ u ∈ T, fee i u := by
  let S := column p T.card
  have hS : ∑ u ∈ S, fee i u = charge i p T.card := by
    unfold S
    rw [column,sum_product,sum_singleton,run_cost]
  have hc : S.card = T.card := by simp [S,column]
  have h1 : ∑ u ∈ S \ T, fee i u ≤ ∑ _u ∈ S \ T, fee i (p,T.card) := by
    apply sum_le_sum
    rintro ⟨a,b⟩ hu
    obtain ⟨ha,hb⟩ := mem_product.mp (mem_sdiff.mp hu).1
    have he : a = p := mem_singleton.mp ha
    subst a
    exact monotone_cost hp i (mem_range.mp hb).le
  have h2 : ∑ _u ∈ T \ S, fee i (p,T.card) ≤ ∑ u ∈ T \ S, fee i u := by
    apply sum_le_sum
    rintro ⟨a,b⟩ hu
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hu
    have he : a = p := ht (a,b) ha
    subst a
    have hg : T.card ≤ b := by
      by_contra! hh
      exact hb (mem_product.mpr ⟨mem_singleton_self p,mem_range.mpr hh⟩)
    exact monotone_cost hp i hg
  rw [sum_const,card_sdiff_comm hc] at h1
  rw [sum_const] at h2
  have h3 := sum_sdiff (f := fee i) (inter_subset_left (s₁ := S) (s₂ := T))
  have h4 := sum_sdiff (f := fee i) (inter_subset_right (s₁ := S) (s₂ := T))
  have he : S \ (S ∩ T) = S \ T := by ext; simp
  have he' : T \ (S ∩ T) = T \ S := by ext; simp
  rw [he] at h3
  rw [he'] at h4
  linarith

theorem encoded_pos {S : Finset Lot} (hs : valid S) : 0 < encoded S :=
  prod_pos (fun u hu => (hs u hu).pos)

theorem profit_log {S : Finset Lot} (hs : valid S) : profit S = log (encoded S) := by
  rw [encoded,Nat.cast_prod,log_prod]
  · rfl
  intro u hu
  exact Nat.cast_ne_zero.mpr (hs u hu).ne_zero

theorem exponent_count {S : Finset Lot} (hs : valid S) (p : ℕ) :
    (encoded S).factorization p = (S.filter fun u => u.1 = p).card := by
  rw [encoded,Nat.factorization_prod_apply,card_filter]
  · apply sum_congr rfl
    intro u hu
    simp only [(hs u hu).factorization,Finsupp.single_apply,eq_comm (a := p)]
  exact fun u hu => (hs u hu).ne_zero

theorem encoded_expense {S : Finset Lot} (hs : valid S) (i : Bool) :
    expense i (encoded S) ≤ outlay i S := by
  have h : ∀ u ∈ S, u.1 ∈ (encoded S).primeFactors := fun u hu =>
    Nat.mem_primeFactors.mpr ⟨hs u hu,dvd_prod_of_mem _ hu,(encoded_pos hs).ne'⟩
  rw [outlay,← sum_fiberwise_of_maps_to h,expense]
  apply sum_le_sum
  intro p hp
  rw [exponent_count hs]
  exact compress (Nat.mem_primeFactors.mp hp).1 (fun _ hu => (mem_filter.mp hu).2) i

end MaxOrder.Packing
