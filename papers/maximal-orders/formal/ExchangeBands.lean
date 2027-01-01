module

public import WindowPrice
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

structure Available (i : Bool) (B Z a : ℝ) (P : Finset Lot) : Prop where
  supply : 16*Z ≤ (P.card:ℝ)
  ok : valid P
  cost : ∀ u ∈ P, |fee i u/B-a| ≤ 1/Z
  value : ∀ u ∈ P, |gain u - a| ≤ 1/Z

variable {R Z B δ ε a b l r : ℝ} {j : ℕ}

def row (l r : ℝ) (j : ℕ) :=
  (primes (exp l) (exp r)) ×ˢ ({j-1} : Finset ℕ)

theorem on_row {u : Lot} (h : u ∈ row l r j) (hl : l ≤ r) :
    u.1.Prime ∧ u.2 = j-1 ∧ l < log u.1 ∧ log u.1 ≤ r := by
  obtain ⟨hp,hk⟩ := mem_product.mp h
  obtain ⟨hl',hr',hp'⟩ := (primes_mem (exp_pos _).le (exp_le_exp.mpr hl)).mp hp
  have ht := (exp_pos _).trans hl'
  refine ⟨hp',mem_singleton.mp hk,?_,?_⟩
  · simpa only [log_exp] using log_lt_log (exp_pos _) hl'
  simpa only [log_exp] using log_le_log ht hr'

theorem row_supply (s : Scale R Z B δ ε) (i : Bool) (h : Center R Z j a)
    (hl : a-16*ε ≤ l) (hr : r ≤ a+16*ε) (hlr : l+8*ε ≤ r) :
    Available i B Z a (row l r j) := by
  have he := s.epos
  have hu : ∀ u ∈ row l r j, |fee i u/B-a| ≤ 1/Z ∧ |gain u - a| ≤ 1/Z := by
    rintro ⟨p,k⟩ hp
    obtain ⟨hp',hk,h1,h2⟩ := on_row hp (by linarith)
    change k = j-1 at hk
    subst k
    have hm : |log p - a| ≤ 16*ε := by
      change l < log p at h1
      change log p ≤ r at h2
      rw [abs_le]
      constructor <;> linarith
    have ht := window_price s h hp' hm i
    exact ⟨ht.1,ht.2.1⟩
  refine ⟨?_,fun u h' => (on_row h' (by linarith)).1,
    fun u hv => (hu u hv).1, fun u hv => (hu u hv).2⟩
  rw [row,card_product,card_singleton,mul_one]
  exact window_count s (by linarith [s.log_size,h.lo,s.hr,(eps_limits s).1])
    (by linarith [h.hi,(eps_limits s).1,size_z s]) hlr

theorem two_rows (s : Scale R Z B δ ε) (hR : 4^100 ≤ R) (i : Bool) :
    ∃ a b P Q, Available i B Z a P ∧ Available i B Z b Q ∧
      1/4 ≤ a-b ∧ a-b ≤ 3 ∧ Disjoint P (selection i B) ∧ Q ⊆ must i B := by
  obtain ⟨j,a,b,ha,hb,h1,h2⟩ := adjacent s hR
  have he := s.epos
  refine ⟨a,b,row (a+8*ε) (a+16*ε) j,row (b-16*ε) (b-8*ε) (j+1),
    row_supply s i ha (by linarith) (by linarith) (by linarith),
    row_supply s i hb (by linarith) (by linarith) (by linarith),h1,h2,?_,?_⟩
  · rw [Finset.disjoint_left]
    rintro ⟨p,k⟩ hp hq
    obtain ⟨hp',hk,h3,h4⟩ := on_row hp (by linarith)
    change k = j-1 at hk
    subst k
    change a+8*ε < log p at h3
    change log p ≤ a+16*ε at h4
    have hw : |log p-a| ≤ 16*ε := by rw [abs_le]; constructor <;> linarith
    exact (mem_selection.mp hq).2.not_gt ((window_price s ha hp' hw i).2.2.1 h3.le)
  rintro ⟨p,k⟩ hp
  obtain ⟨hp',hk,h3,h4⟩ := on_row hp (by linarith)
  change k = j+1-1 at hk
  subst k
  change b-16*ε < log p at h3
  change log p ≤ b-8*ε at h4
  have hw : |log p-b| ≤ 16*ε := by rw [abs_le]; constructor <;> linarith
  exact mem_must.mpr ⟨hp',(window_price s hb hp' hw i).2.2.2 h4⟩

end MaxOrder.Packing
