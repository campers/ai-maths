module

public import SwitchMass
public import Mathlib.NumberTheory.Primorial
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

def bound (j : ℕ) := (29/10:ℝ) / (j-1/2)

theorem binomial_log {P : ℕ} {S : Finset ℕ}
    (hs : ∀ p ∈ S, p.Prime ∧ P < p ∧ p ≤ P+P) :
    ∑ p ∈ S, log p ≤ 2*P*log 2 := by
  have hk := primorial_add_le (le_refl P)
  rw [primorial_add] at hk
  have hd := (Nat.le_of_mul_le_mul_left hk (primorial_pos _)).trans
    (Nat.choose_le_two_pow (P+P) P)
  let A := (Ico (P+1) (P+P+1)).filter Nat.Prime
  have he : ∏ p ∈ A, (p:ℝ) ≤ 2^(P+P) := by
    rw [← Nat.cast_prod]
    exact_mod_cast hd
  have hh : ∀ p ∈ A, 0 < (p:ℝ) :=
    fun _ h => Nat.cast_pos.mpr (mem_filter.mp h).2.pos
  have hu := log_le_log (prod_pos hh) he
  rw [log_prod (fun p hp => (hh p hp).ne'),log_pow] at hu
  have hi : S ⊆ A := fun p h => mem_filter.mpr
    ⟨mem_Ico.mpr ⟨(hs p h).2.1,Nat.lt_succ_iff.mpr (hs p h).2.2⟩,(hs p h).1⟩
  push_cast at hu
  refine (sum_le_sum_of_subset_of_nonneg hi (fun p hp _ => ?_)).trans ?_
  · exact log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_le)
  linarith

theorem block_mass {j : ℕ} (hj : 7 ≤ j) {S : Finset ℕ}
    (hs : ∀ p ∈ S, p.Prime ∧ 2^j < p ∧ p ≤ 2^(j+1)) :
    ∑ p ∈ S, mass p ≤ bound j - bound (j+1) := by
  have hj7 : (7:ℝ) ≤ j := by exact_mod_cast hj
  have hj0 : 0 < (j:ℝ) := by linarith
  have h2 : 0 < log 2 := by linarith [log_two_gt_d9]
  have hn := binomial_log (P := 2^j) (S := S) (by
    intro p h
    obtain ⟨hp,hg,hf⟩ := hs p h
    exact ⟨hp,hg,by simpa only [pow_succ,mul_two] using hf⟩)
  push_cast at hn
  let b : ℝ := 2^j * (j * log 2)^2
  have hb : 0 < b := by unfold b; positivity
  have hm : ∑ p ∈ S, mass p ≤ (2*2^j*log 2) / b := by
    apply le_trans _ (div_le_div_of_nonneg_right hn hb.le)
    rw [sum_div]
    apply sum_le_sum
    intro p h
    have hp := (hs p h).1
    have hl := logp hp
    have hu : (2:ℝ)^j + 1 ≤ p := by exact_mod_cast (hs p h).2.1
    have hy := log_le_log (by positivity) (by linarith : (2:ℝ)^j ≤ p)
    rw [log_pow] at hy
    apply (mass_le hp).trans
    have hp1 : 0 < (p:ℝ)-1 := by linarith [cast_ge hp]
    rw [div_le_div_iff₀ (by positivity) hb,one_mul]
    calc
      b ≤ ((p:ℝ)-1)*(log p)^2 := by
        unfold b
        gcongr
        linarith
      _ = _ := by ring
  apply hm.trans
  rw [bound,bound,Nat.cast_succ]
  have hm' : 0 < (j:ℝ)-1/2 := by linarith
  have hp' : 0 < (j:ℝ)+1-1/2 := by linarith
  have hm2 : 0 < 2*(j:ℝ)-1 := by linarith
  have hp2 : 0 < 2*((j:ℝ)+1)-1 := by linarith
  unfold b
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right log_two_gt_d9.le (sq_nonneg (j:ℝ))]

theorem finite_tail {j : ℕ} (hj : 7 ≤ j) (d : ℕ) {S : Finset ℕ}
    (hs : ∀ p ∈ S, p.Prime ∧ 2^j < p ∧ p ≤ 2^(j+d)) :
    ∑ p ∈ S, mass p ≤ bound j := by
  induction d generalizing j S with
  | zero =>
    have he : S = ∅ := eq_empty_of_forall_notMem (by
      intro p hp
      exact (hs p hp).2.1.not_ge (hs p hp).2.2)
    have h : (7:ℝ) ≤ j := by exact_mod_cast hj
    rw [he,sum_empty,bound]
    exact div_nonneg (by norm_num) (by linarith)
  | succ d ih =>
    rw [← sum_filter_add_sum_filter_not S (fun p => p ≤ 2^(j+1))]
    have h1 := block_mass hj (S := S.filter (fun p => p ≤ 2^(j+1))) (by
      intro p hp
      obtain ⟨h,he⟩ := mem_filter.mp hp
      exact ⟨(hs p h).1,(hs p h).2.1,he⟩)
    have h2 := ih (j := j+1) (by omega) (S := S.filter (fun p => ¬p ≤ 2^(j+1))) (by
      intro p hp
      obtain ⟨h,he⟩ := mem_filter.mp hp
      exact ⟨(hs p h).1,not_le.mp he,by rw [show j+1+d=j+d.succ by omega];exact (hs p h).2.2⟩)
    linarith

theorem tail_mass {j : ℕ} (hj : 7 ≤ j) {S : Finset ℕ}
    (hs : ∀ p ∈ S, p.Prime ∧ 2^j < p) :
    ∑ p ∈ S, mass p ≤ bound j := by
  apply finite_tail hj (S.sup id)
  intro p hp
  exact ⟨(hs p hp).1,(hs p hp).2, (le_sup (f := id) hp).trans
    (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..)))⟩

theorem total_mass {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime ∧ 5 ≤ p) :
    ∑ p ∈ S, mass p ≤ 93/100 := by
  rw [← sum_filter_add_sum_filter_not S (fun p => p ≤ 128)]
  have h := mass_small (S := S.filter (fun p => p ≤ 128)) (by
    intro p hp
    obtain ⟨h,he⟩ := mem_filter.mp hp
    exact ⟨(hs p h).1,(hs p h).2,he⟩)
  have h2 := tail_mass (j := 7) (by decide) (S := S.filter (fun p => ¬p ≤ 128)) (by
    intro p hp
    obtain ⟨h,he⟩ := mem_filter.mp hp
    exact ⟨(hs p h).1,not_le.mp he⟩)
  have hb : bound 7 ≤ 45/100 := by norm_num [bound]
  linarith

end MaxOrder.Doubles
