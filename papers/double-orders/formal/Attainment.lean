module

public import Compressed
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

def initial (m : ℕ) :=
  m.primeFactors.biUnion (fun p => column p (m.factorization p))

theorem initial_valid (m : ℕ) : valid (initial m) := by
  intro u hu
  obtain ⟨p,hp,h⟩ := mem_biUnion.mp hu
  unfold eligible
  rw [mem_singleton.mp (mem_product.mp h).1]
  exact (Nat.mem_primeFactors.mp hp).1

theorem initial_sum (m : ℕ) (f : Lot → ℝ) : ∑ u ∈ initial m, f u =
    ∑ p ∈ m.primeFactors, ∑ j ∈ range (m.factorization p), f (p,j) := by
  have hd : (↑m.primeFactors : Set ℕ).PairwiseDisjoint
      (fun p => column p (m.factorization p)) := by
    intro p _ q _ h
    rw [Function.onFun,Finset.disjoint_left]
    intro u hu hv
    have h1 := mem_singleton.mp (mem_product.mp hu).1
    have h2 := mem_singleton.mp (mem_product.mp hv).1
    exact h (h1.symm.trans h2)
  rw [initial,sum_biUnion hd]
  simp only [column,sum_product,sum_singleton]

theorem initial_profit {m : ℕ} (hm : 0 < m) : profit (initial m) = log m := by
  rw [profit,initial_sum]
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hm.ne',Nat.cast_prod]
  rw [log_prod]
  · simp [gain,log_pow]
  intro p hp
  exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (Nat.mem_primeFactors.mp hp).1.ne_zero)

theorem initial_outlay (i : Bool) (m : ℕ) : outlay i (initial m) = expense i m := by
  rw [outlay,initial_sum,expense]
  exact sum_congr rfl (fun _ _ => run_cost ..)

theorem choices_iff {v : ℝ} {i : Bool} {d : ℕ} :
    v ∈ choices i d ↔ ∃ m : ℕ, 0 < m ∧ expense i m ≤ d ∧ log m = v := by
  constructor
  · rintro ⟨S,hs,hk,rfl⟩
    exact ⟨encoded S,encoded_pos hs,(encoded_expense hs i).trans hk,(profit_log hs).symm⟩
  rintro ⟨m,hm,he,rfl⟩
  exact ⟨initial m,initial_valid m,(initial_outlay i m).trans_le he,initial_profit hm⟩

theorem attained (i : Bool) (d : ℕ) : IsGreatest (choices i d) (optimum i d) := by
  let A := {T ∈ (selection i (2*d)).powerset | outlay i T ≤ d}
  have hne : A.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [outlay]⟩⟩
  obtain ⟨S,hS,hmax⟩ := exists_max_image A profit hne
  obtain ⟨h,hs⟩ := mem_filter.mp hS
  have ht := mem_powerset.mp h
  have hmem : profit S ∈ choices i d :=
    ⟨S,fun u hu => selection_valid i _ u (ht hu),hs,rfl⟩
  have hbig : IsGreatest (choices i d) (profit S) := by
    refine ⟨hmem,?_⟩
    rintro v ⟨T,hv,hk,rfl⟩
    apply hmax
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_,hk⟩
    intro u hu
    have hp := hv u hu
    refine mem_selection.mpr ⟨hp,(rate_iff hp).mpr ?_⟩
    have hh : fee i u ≤ outlay i T :=
      single_le_sum (fun v hx => fee_nonneg (hv v hx) i) hu
    have hl : log 2 ≤ gain u := log_le_log (by norm_num) (cast_ge hp)
    nlinarith [Sieve.log_two_bounds.1,Nat.cast_nonneg (α := ℝ) d]
  rw [optimum,hbig.csSup_eq]
  exact hbig

end MaxOrder.Packing
