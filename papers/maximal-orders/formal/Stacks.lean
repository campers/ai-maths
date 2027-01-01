module

public import Room
public import NicolasSums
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

def height (Z : ℝ) (i : Bool) (p : ℕ) :=
  max 1 ⌊Sieve.level Z (mult i) p⌋₊

def towerSet (x Z : ℝ) (i : Bool) :=
  (primes 1 x).biUnion fun p => column p (height Z i p)

theorem stack_mem {x Z : ℝ} {i : Bool} {p k : ℕ} :
    (p,k) ∈ towerSet x Z i ↔ p ∈ primes 1 x ∧ k < height Z i p := by
  simp [towerSet,column]

theorem height_iff {p k : ℕ} {i : Bool} {B : ℝ} (hp : p.Prime) (hb : 0 < B)
    (hk : 1 ≤ k) (he : ¬(i = true ∧ p = 2 ∧ k = 1)) :
    k < height (log B) i p ↔ rate i (p,k) ≤ B := by
  have h : eligible (p,k) := hp
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0:ℝ) < p := by linarith
  have hl := log_pos hp1
  have hw : 0 < 1-1/(p:ℝ) := by
    rw [sub_pos,div_lt_one hp0]
    exact hp1
  rw [height,lt_max_iff,or_iff_right (not_lt.mpr hk),← Nat.succ_le_iff,
    level_iff hp (by omega),rate_iff h, fee_high hp i hk he]
  change _ ↔ _ ≤ B * log p
  rw [← log_le_log_iff (by positivity) (mul_pos hb hl),
    log_mul (by positivity) (by positivity),log_mul hb.ne' hl.ne',
    log_pow,log_pow,Sieve.offset]
  constructor <;> intro hu <;> linarith

theorem two_height {B : ℝ} (hb : 16 ≤ B) (i : Bool) : 2 ≤ height (log B) i 2 := by
  have he : rate false (2,1) ≤ B := by
    rw [rate_iff (show eligible (2,1) from Nat.prime_two),fee_at_two]
    change _ ≤ B * log ((2:ℕ):ℝ)
    rw [Nat.cast_ofNat]
    nlinarith [Sieve.log_two_bounds.1]
  have ht := (height_iff Nat.prime_two (by linarith : 0 < B)
    (by decide : 1 ≤ 1) (by simp : ¬(false = true ∧ 2 = 2 ∧ 1 = 1))).mpr he
  cases i
  · exact ht
  rw [height,lt_max_iff] at ht
  have hl : 2 ≤ ⌊Sieve.level (log B) (mult false) 2⌋₊ := by omega
  rw [level_iff Nat.prime_two (by decide)] at hl
  apply le_max_of_le_right
  rw [level_iff Nat.prime_two (by decide)]
  have h0 : log (1-1/(2:ℝ)) ≤ 0 := log_nonpos (by norm_num) (by norm_num)
  norm_num [mult,Sieve.offset] at hl ⊢
  norm_num at h0
  linarith

theorem towerSet_sum {B x : ℝ} (hb : 16 ≤ B) (hx : 1 ≤ x) (i : Bool) :
    ∑ u ∈ towerSet x (log B) i, saved u = primeSum x (log B) (mult i) := by
  have hd : (↑(primes 1 x) : Set ℕ).PairwiseDisjoint
      (fun p => column p (height (log B) i p)) := by
    intro p _ q _ h
    rw [Function.onFun,Finset.disjoint_left]
    intro u hu hv
    have h1 := mem_singleton.mp (mem_product.mp hu).1
    have h2 := mem_singleton.mp (mem_product.mp hv).1
    exact h (h1.symm.trans h2)
  rw [towerSet,sum_biUnion hd,primeSum]
  apply sum_congr rfl
  intro p hp
  have hp' := ((primes_mem zero_le_one hx).mp hp).2.2
  have he : p = 2 → 2 ≤ height (log B) i p := by
    rintro rfl
    exact two_height hb i
  rw [column,sum_product,sum_singleton,run_saved (k := height (log B) i p) hp' (le_max_left _ _) he,amount]
  congr 1
  unfold height
  omega

end MaxOrder.Packing
