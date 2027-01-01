module

public import Stacks
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section
namespace MaxOrder.Packing
open Finset Real Main

variable {R Z B δ ε : ℝ}

theorem small_in (hb : 16 ≤ B) :
    towerSet B (log B) false ⊆ selection false B := by
  rintro ⟨p,k⟩ hu
  obtain ⟨hp,hk⟩ := stack_mem.mp hu
  obtain ⟨hp1,hu',hp'⟩ := (primes_mem zero_le_one (by linarith : 1 ≤ B)).mp hp
  refine mem_selection.mpr ⟨hp',?_⟩
  rcases Nat.eq_zero_or_pos k with h|h
  · subst k
    rw [rate_iff (show eligible (p,0) from hp'),(fee_first hp').1]
    change (p:ℝ) ≤ B * log p
    by_cases h4 : (4:ℝ) ≤ p
    · have hlog := log_le_log (by norm_num : (0:ℝ) < 4) h4
      rw [show (4:ℝ) = 2*2 by norm_num,log_mul (by norm_num) (by norm_num)] at hlog
      nlinarith [Sieve.log_two_bounds.1]
    have hlog := log_le_log (by norm_num : (0:ℝ) < 2) (cast_ge hp')
    nlinarith [Sieve.log_two_bounds.1]
  exact (height_iff hp' (by linarith) h (by simp)).mp hk

theorem scale_large (s : Scale R Z B δ ε) : 16 ≤ B := by
  have h := add_one_le_exp Z
  rw [← s.hb] at h
  linarith [s.zsize,s.hr]

theorem top_log (s : Scale R Z B δ ε) :
    B ≤ 4*B*Z ∧ log (4*B*Z) ≤ 2*Z := by
  have hz := s.zpos
  have hb := s.bpos
  rw [log_mul (by positivity) hz.ne',log_mul (by norm_num) hb.ne',s.blog,s.zlog]
  constructor
  · nlinarith [s.zsize,s.hr]
  linarith [s.zsize,s.hr, log_le_self (show (0:ℝ) ≤ 4 by norm_num)]

theorem selected_prime (s : Scale R Z B δ ε) {p k : ℕ} {i : Bool}
    (hu : (p,k) ∈ selection i B) : (p:ℝ) ≤ 4*B*Z := by
  obtain ⟨hp,ht⟩ := mem_selection.mp hu
  have hb := scale_large s
  have hfee := (rate_iff hp).mp ht
  have hg := selected_gain hb hu
  change log (p:ℝ) ≤ 4*log B at hg
  rw [s.blog] at hg
  change fee i (p,k) ≤ B*log p at hfee
  change p.Prime at hp
  by_cases h2 : p = 2
  · subst p
    push_cast
    linarith [(top_log s).1]
  have h1 : (p:ℝ) ≤ 2 * fee i (p,k) := by
    rcases Nat.eq_zero_or_pos k with he|he
    · subst k
      cases i
      · rw [(fee_first hp).1]; linarith [cast_ge hp]
      rw [(fee_first hp).2,ite_eq_right h2]; linarith [cast_ge hp]
    have h3 : (p:ℝ)^2 ≤ (p:ℝ)^(k+1) :=
      pow_le_pow_right₀ (by linarith [cast_ge hp]) (by omega)
    have h4 := (fee_bounds (k := k) hp i).2.2.resolve_right (by simp [h2])
    nlinarith [cast_ge hp]
  have h3 : (p:ℝ) ≤ 8*B*Z := by
    linarith [mul_le_mul_of_nonneg_left hg s.bpos.le]
  have hb' := s.bpos
  have hz := s.zpos
  have h4 := log_le_log (show (0:ℝ)<p by linarith [cast_ge hp]) h3
  rw [log_mul (by positivity) hz.ne',log_mul (by norm_num) hb'.ne',s.blog,s.zlog] at h4
  have h5 : log p ≤ 2*Z := by
    linarith [log_le_self (show (0:ℝ) ≤ 8 by norm_num),s.zsize,s.hr]
  linarith [mul_le_mul_of_nonneg_left h5 hb'.le]

theorem large_out (s : Scale R Z B δ ε) :
    selection true B ⊆ towerSet (4*B*Z) (log B) true := by
  rintro ⟨p,k⟩ hu
  obtain ⟨hp,hr⟩ := mem_selection.mp hu
  change p.Prime at hp
  have hb := scale_large s
  have h1 : 1 ≤ 4*B*Z := by linarith [(top_log s).1]
  refine stack_mem.mpr ⟨(primes_mem zero_le_one h1).mpr
    ⟨by linarith [cast_ge hp],selected_prime s hu,hp⟩,?_⟩
  rcases Nat.eq_zero_or_pos k with hk|hk
  · subst k; exact lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  by_cases he : true = true ∧ p = 2 ∧ k = 1
  · obtain ⟨_,rfl,rfl⟩ := he
    exact two_height hb true
  exact (height_iff hp s.bpos hk he).mpr hr

theorem savings (B : ℝ) (S : Finset Lot) :
    balance true B S - balance false B S = (∑ u ∈ S, saved u)/B := by
  rw [balance,balance,← sum_sub_distrib,sum_div]
  apply sum_congr rfl
  intro u _
  rw [margin,margin,saved,sub_div]
  ring

theorem dual_gap (s : Scale R Z B δ ε) (n : ℕ) :
    primeSum B Z 1 / B ≤ dual true n B - dual false n B ∧
    dual true n B - dual false n B ≤ primeSum (4*B*Z) Z 2 / B := by
  have hb := scale_large s
  have h1 : 1 ≤ 4*B*Z := by linarith [(top_log s).1]
  have hlo := best_balance (i := true) s.bpos (selection_valid false B)
    (filter_subset _ _) (Subset.refl (selection true B))
  have hhi := balance_max false s.bpos (selection_valid true B)
  have hl : primeSum B Z 1 ≤ ∑ u ∈ selection false B, saved u := by
    have he := towerSet_sum hb (by linarith : 1 ≤ B) false
    rw [s.blog] at he
    change primeSum B Z (mult false) ≤ _
    rw [← he,← s.blog]
    exact sum_le_sum_of_subset_of_nonneg (small_in hb)
      (fun u hu _ => saved_nonneg (selection_valid false B u hu))
  have hu : ∑ u ∈ selection true B, saved u ≤ primeSum (4*B*Z) Z 2 := by
    have he := towerSet_sum hb h1 true
    change _ ≤ primeSum (4*B*Z) Z (mult true)
    nth_rw 2 [← s.blog]
    rw [← he]
    apply sum_le_sum_of_subset_of_nonneg (large_out s)
    rintro ⟨p,k⟩ hp _
    exact saved_nonneg ((primes_mem zero_le_one h1).mp (stack_mem.mp hp).1).2.2
  unfold dual
  constructor
  · refine (div_le_div_of_nonneg_right hl s.bpos.le).trans ?_
    rw [← savings]
    linarith
  refine le_trans ?_ (div_le_div_of_nonneg_right hu s.bpos.le)
  rw [← savings]
  linarith

end MaxOrder.Packing
