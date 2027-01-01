module

public import SwitchTail
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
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

theorem log_irrational {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    Irrational (log p / log 3) := by
  rintro ⟨q,he⟩
  have hh := logp hp
  have hl : 0 < log 3 := by linarith [log_three_gt_d9]
  have hd := q.den_pos
  rw [Rat.cast_def,div_eq_div_iff (by positivity : (q.den:ℝ) ≠ 0) hl.ne'] at he
  have hn : 0 < q.num := by
    have ht := pos_of_mul_pos_left (he.symm ▸ (mul_pos hh
      (Nat.cast_pos.mpr hd : (0:ℝ) < q.den)) : 0 < (q.num:ℝ)*log 3) hl.le
    exact_mod_cast ht
  have ht : (p:ℝ)^q.den = 3^q.num.toNat := by
    apply log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
    rw [log_pow,log_pow,← Int.cast_natCast (n := q.num.toNat),Int.toNat_of_nonneg hn.le]
    linarith
  have heq : p^q.den = 3^q.num.toNat := by exact_mod_cast ht
  have hc := Nat.Coprime.pow q.den q.num.toNat
    ((Nat.coprime_primes hp Nat.prime_three).mpr (by omega))
  have h1 := hc.eq_one_of_dvd (dvd_of_eq heq)
  exact (Nat.one_lt_pow hd.ne' hp.one_lt).ne h1.symm

def edge (p : ℕ) := log (((p:ℝ)-1) / log p)
def start (p : ℕ) := edge p - width p
def arc (p : ℕ) (k : ℤ) :=
  Set.Ico (start p + k*log p) (start p + k*log p + width p)
def periodic (p : ℕ) : Set ℝ := ⋃ k : ℤ, arc p k
def first (p : ℕ) := Set.Ico (edge p) (edge p + width p)

theorem periodic_mem {p : ℕ} {z : ℝ} :
    z ∈ periodic p ↔ ∃ k : ℤ, start p + k*log p ≤ z ∧ z < start p + k*log p + width p :=
  Set.mem_iUnion

theorem periodic_move {p : ℕ} {z : ℝ} (j : ℤ) (h : z ∈ periodic p) :
    z+j*log p ∈ periodic p := by
  obtain ⟨k,hl,hu⟩ := periodic_mem.mp h
  refine periodic_mem.mpr ⟨k+j,?_⟩
  rw [Int.cast_add]
  constructor <;> linarith

theorem third_width : 35/100*log 3 < width 3 ∧ mass 3 ≤ 37/100 := by
  have h3 : 0 < log 3 := by linarith [log_three_gt_d9]
  norm_num [mass,width,log_div (show (3:ℝ) ≠ 0 by norm_num) (show (2:ℝ) ≠ 0 by norm_num)]
  constructor
  · linarith [log_three_gt_d9,log_two_lt_d9]
  rw [div_le_iff₀ h3]
  linarith [log_two_gt_d9,log_three_lt_d9]

theorem cover_three {d : ℝ} (hd : d ∈ Set.Ioo (33/100*log 3) (34/100*log 3)) (z : ℝ) :
    z ∈ periodic 3 ∨ z+d ∈ periodic 3 ∨ z+(d+d) ∈ periodic 3 := by
  have h : 0 < log 3 := by linarith [log_three_gt_d9]
  have h' : log (3:ℕ) = log 3 := by norm_num
  let j := ⌊(z-start 3)/log 3⌋
  have hj : (j:ℝ)*log 3 ≤ z-start 3 := (le_div_iff₀ h).mp (Int.floor_le _)
  have hj' : z-start 3 < ((j:ℝ)+1)*log 3 := (div_lt_iff₀ h).mp (Int.lt_floor_add_one _)
  obtain ⟨ha,hb⟩ := hd
  have hw := third_width.1
  by_cases h1 : z < start 3+j*log 3 + width 3
  · left
    exact periodic_mem.mpr ⟨j,by rw [h'];linarith,by rw [h'];linarith⟩
  right
  by_cases he : start 3+((j:ℝ)+1)*log 3 ≤ z+d
  · left
    refine periodic_mem.mpr ⟨j+1,?_⟩
    rw [h',Int.cast_add,Int.cast_one]
    constructor <;> linarith
  right
  refine periodic_mem.mpr ⟨j+1,?_⟩
  rw [h',Int.cast_add,Int.cast_one]
  constructor <;> linarith

theorem three_shifts {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    ∃ m : ℤ, ∀ z : ℝ, z ∈ periodic 3 ∨ z+m*log p ∈ periodic 3 ∨
      z+(m*log p+m*log p) ∈ periodic 3 := by
  have hv := dense_addSubgroupClosure_pair_iff.mpr (log_irrational hp h5)
  obtain ⟨d,hd,h⟩ := hv.exists_between (by linarith [log_three_gt_d9] :
    33/100*log 3 < 34/100*log 3)
  obtain ⟨m,n,hn⟩ := AddSubgroup.mem_closure_pair.mp hd
  rw [zsmul_eq_mul,zsmul_eq_mul] at hn
  refine ⟨m,fun z => ?_⟩
  rcases cover_three h z with he|he|he
  · exact Or.inl he
  · right;left
    have hx := periodic_move (-n) he
    norm_num only [Nat.cast_ofNat,Int.cast_neg] at hx
    rw [show z+d+ -(n:ℝ)*log 3 = z+m*log p by linarith] at hx
    exact hx
  right;right
  have hx := periodic_move (-(n+n)) he
  norm_num only [Nat.cast_ofNat,Int.cast_neg,Int.cast_add] at hx
  rw [show z+(d+d)+ -((n:ℝ)+n)*log 3 = z+(m*log p+m*log p) by linarith] at hx
  exact hx

end MaxOrder.Doubles
