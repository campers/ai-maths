module

public import CycleCost
public import SpectrumLower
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

open scoped MatrixGroups
open TorsionCount

theorem totient_charge {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    charge true p k = if 2 < p^k then ((p^k).totient : ℝ) else 0 := by
  obtain _|k := k
  · omega
  have he : 2 < p^(k+1) ↔ ¬(p = 2 ∧ k = 0) := by
    rcases k with _|k
    · have := hp.two_le
      rw [pow_one]
      omega
    have h : 2 < p^(k+1+1) := by
      apply lt_of_lt_of_le _ (Nat.pow_le_pow_right hp.pos (by omega : 2 ≤ k+1+1))
      nlinarith [hp.two_le]
    simp [h]
  simp only [he,charge,Nat.totient_prime_pow_succ hp]
  simp only [Nat.succ_ne_zero,false_or,true_and,Nat.succ.injEq,ite_true,Nat.cast_mul,
    Nat.cast_sub hp.pos,Nat.cast_pow,Nat.cast_one]
  by_cases h : p = 2 ∧ k = 0
  · simp [h]
  rw [ite_eq_right h,ite_eq_left h,pow_succ]
  have h0 : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  field_simp

theorem weight_cost (m : ℕ) : expense true m = TorsionCount.weight m := by
  rw [expense,weight,TorsionCount.primes,Nat.cast_sum,sum_filter]
  exact sum_congr rfl (fun _ hp => totient_charge (Nat.mem_primeFactors.mp hp).1
    (Nat.pos_of_ne_zero (exponent_ne hp)))

theorem allocation_one {m d : ℕ} (h : hasAllocation m 1 d) : weight m ≤ d := by
  obtain ⟨f,hf,hprod,hcost⟩ := h
  rw [weight_eq]
  refine le_trans (sum_le_sum ?_) hcost
  intro i hi
  have h1 : (factor m i).totient / f i ∣ 1 :=
    (dvd_prod_of_mem (fun j => (factor m j).totient / f j) hi).trans hprod
  have h2 := Nat.div_mul_cancel (show f i ∣ (factor m i).totient from (hf i).2)
  rw [Nat.eq_one_of_dvd_one h1,one_mul] at h2
  have h3 : 2 ≤ (factor m i).totient := by
    have hh := factor_large i
    have ht := Nat.totient_pos.mpr (by omega : 0 < factor m i)
    have he : (factor m i).totient ≠ 1 := by rw [Ne,Nat.totient_eq_one_iff]; omega
    omega
  rw [h2,ite_eq_left h3]

theorem integral_necessary {m d : ℕ} (hm : 0 < m) (g : GL (Fin d) ℤ)
    (hg : orderOf g = m) : weight m ≤ d := by
  let r : Matrix (Fin d) (Fin d) ℤ →+* Matrix (Fin d) (Fin d) ℚ :=
    (Int.castRingHom ℚ).mapMatrix
  have hr : Function.Injective r := Matrix.map_injective (Int.cast_injective (α := ℚ))
  have h : orderOf (r g) = m := by
    rw [← hg,← orderOf_units]
    apply Nat.dvd_antisymm
    · rw [orderOf_dvd_iff_pow_eq_one,← map_pow,pow_orderOf_eq_one,map_one]
    rw [orderOf_dvd_iff_pow_eq_one]
    apply hr
    rw [map_pow,map_one,pow_orderOf_eq_one]
  have hk := matrix_allocation (r g) hm h
  rw [Module.finrank_self] at hk
  exact allocation_one hk

end MaxOrder.Packing
