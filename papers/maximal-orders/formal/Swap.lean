module

public import ExchangeBands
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

theorem sum_near {P : Finset Lot} {a Z : ℝ} {f : Lot → ℝ} {k : ℕ}
    (hk : P.card = k) (h : ∀ u ∈ P, |f u-a| ≤ 1/Z) :
    |∑ u ∈ P, f u - (k:ℝ)*a| ≤ k/Z := by
  have he : ∑ _u ∈ P, a = (k:ℝ)*a := by rw [sum_const,hk,nsmul_eq_mul]
  calc
    _ = |∑ u ∈ P, (f u-a)| := by rw [sum_sub_distrib,he]
    _ ≤ ∑ u ∈ P, |f u-a| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _u ∈ P, 1/Z := sum_le_sum h
    _ = _ := by rw [sum_const,hk,nsmul_eq_mul,mul_one_div]

theorem exchange_size {a b Z T : ℝ} (hz : 10000 ≤ Z)
    (h1 : 1/4 ≤ a-b) (h2 : a-b ≤ 3) (ht : 0 ≤ T) (ht' : T ≤ 4*Z) :
    ∃ k : ℕ, (k:ℝ) ≤ 16*Z ∧
      k*(a-b)+2*(k:ℝ)/Z ≤ T ∧ T ≤ k*(a-b)-2*(k:ℝ)/Z+68 := by
  let c := a-b+2/Z
  have hz' : 0 < Z := by linarith
  have hd : 2/Z ≤ 1 := by rw [div_le_one hz']; linarith
  have hc : 1/4 ≤ c := by unfold c; linarith [show 0 < 2/Z by positivity]
  have hc' : 0 < c := by linarith
  let k := ⌊T/c⌋₊
  have h3 : (k:ℝ)*c ≤ T := (le_div_iff₀ hc').mp (Nat.floor_le (div_nonneg ht hc'.le))
  have h4 : T < ((k:ℝ)+1)*c := (div_lt_iff₀ hc').mp (Nat.lt_floor_add_one _)
  have h5 : (k:ℝ) ≤ 16*Z := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have h6 : 2*(k:ℝ)/Z ≤ 32 := by rw [div_le_iff₀ hz']; linarith
  unfold c at h3 h4
  rw [mul_add,mul_div_assoc',mul_comm (k:ℝ) 2] at h3
  rw [add_mul,one_mul,mul_add,mul_div_assoc',mul_comm (k:ℝ) 2] at h4
  exact ⟨k,h5,h3,by linarith⟩

theorem swap {i : Bool} {n k : ℕ} {B Z a b : ℝ} {S P Q : Finset Lot}
    (hs : valid S) (hp : valid P) (hq : Q ⊆ S) (hd : Disjoint P S)
    (hp' : P.card = k) (hq' : Q.card = k)
    (hpc : ∀ u ∈ P, |fee i u/B-a| ≤ 1/Z) (hqc : ∀ u ∈ Q, |fee i u/B-b| ≤ 1/Z)
    (hpv : ∀ u ∈ P, |gain u-a| ≤ 1/Z) (hqv : ∀ u ∈ Q, |gain u-b| ≤ 1/Z)
    (hb : 0 < B)
    (ht : k*(a-b)+2*(k:ℝ)/Z ≤ ((n:ℝ)-outlay i S)/B)
    (ht' : ((n:ℝ)-outlay i S)/B ≤ k*(a-b)-2*(k:ℝ)/Z+68) :
    profit S + ((n:ℝ)-outlay i S)/B ≤ optimum i n + 68 := by
  let W := P ∪ (S \ Q)
  have hw : valid W := by
    intro u hu
    rcases mem_union.mp hu with h|h
    · exact hp u h
    exact hs u (mem_sdiff.mp h).1
  have h1 := (abs_le.mp (sum_near (f := fun u => fee i u/B) hp' hpc)).2
  have h2 := (abs_le.mp (sum_near (f := fun u => fee i u/B) hq' hqc)).1
  rw [← sum_div] at h1 h2
  have hd' : Disjoint P (S \ Q) := hd.mono_right sdiff_subset
  have he : outlay i W = outlay i P + outlay i S - outlay i Q := by
    unfold outlay W
    rw [sum_union hd']
    linarith [sum_sdiff (f := fee i) hq]
  have hc : outlay i W ≤ n := by
    rw [he]
    have h : (outlay i P - outlay i Q)/B ≤ ((n:ℝ)-outlay i S)/B := by
      rw [sub_div]
      unfold outlay at ht ⊢
      rw [mul_div_assoc] at ht
      linarith
    linarith [(div_le_div_iff_of_pos_right hb).mp h]
  have he' : profit W = profit P + profit S - profit Q := by
    unfold profit W
    rw [sum_union hd']
    linarith [sum_sdiff (f := gain) hq]
  have hl := le_opt hw hc
  rw [he'] at hl
  have h3 := (abs_le.mp (sum_near (f := gain) hp' hpv)).1
  have h4 := (abs_le.mp (sum_near (f := gain) hq' hqv)).2
  change -(↑k/Z) ≤ profit P - (k:ℝ)*a at h3
  change profit Q - (k:ℝ)*b ≤ k/Z at h4
  rw [mul_div_assoc] at ht'
  linarith

end MaxOrder.Packing
