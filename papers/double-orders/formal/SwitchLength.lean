module

public import ThreeShifts
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real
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

theorem periodic_meas (p : ℕ) : MeasurableSet (periodic p) :=
  MeasurableSet.iUnion fun _ => measurableSet_Ico

theorem arc_length {p : ℕ} (hp : p.Prime) (k : ℤ) :
    volume.real (arc p k) = width p := by
  rw [arc,Real.volume_real_Ico,add_sub_cancel_left,max_eq_left (width_bounds hp).1.le]

theorem first_length {p : ℕ} (hp : p.Prime) : volume.real (first p) = width p := by
  rw [first,Real.volume_real_Ico,add_sub_cancel_left,max_eq_left (width_bounds hp).1.le]

theorem period_length {p : ℕ} (hp : p.Prime) {a b : ℝ} (hab : a ≤ b) :
    volume.real (Set.Ico a b ∩ periodic p) ≤ (b-a)*mass p + 3*width p := by
  let x := (a-start p)/log p
  let y := (b-start p)/log p
  let F := Icc (⌊x⌋-1) ⌊y⌋
  have hl := logp hp
  have hw := (width_bounds hp).2.2
  have he : Set.Ico a b ∩ periodic p ⊆ ⋃ i ∈ F, arc p i := by
    rintro t ⟨ht,ht'⟩
    obtain ⟨k,h1,h2⟩ := periodic_mem.mp ht'
    have h3 : x < (k:ℝ)+1 := by
      unfold x
      rw [div_lt_iff₀ hl]
      linarith [ht.1]
    have h4 : (k:ℝ) ≤ y := by
      unfold y
      rw [le_div_iff₀ hl]
      linarith [ht.2]
    have h5 : ⌊x⌋ < k+1 := by exact_mod_cast lt_of_le_of_lt (Int.floor_le x) h3
    have hk : k ∈ F := mem_Icc.mpr ⟨by omega,Int.le_floor.mpr h4⟩
    exact Set.mem_iUnion₂.mpr ⟨k,hk,h1,h2⟩
  have hf : (F.card:ℝ) ≤ (b-a)/log p+3 := by
    have hxy : x ≤ y := div_le_div_of_nonneg_right (by linarith) hl.le
    have hj := Int.floor_mono hxy
    have hh : (F.card : ℤ) = ⌊y⌋+1-(⌊x⌋-1) := by
      rw [show F = Icc (⌊x⌋-1) ⌊y⌋ from rfl, Int.card_Icc,Int.toNat_of_nonneg (by omega)]
    have hx : y-x = (b-a)/log p := by unfold y x;ring
    rw [← Int.cast_natCast,hh,← hx]
    push_cast
    linarith [Int.floor_le y,Int.lt_floor_add_one x]
  have ht : volume (⋃ i ∈ F, arc p i) ≠ ⊤ := by
    apply ne_of_lt
    exact measure_biUnion_lt_top F.finite_toSet (fun _ _ => measure_Ico_lt_top)
  calc
    _ ≤ _ := measureReal_mono he ht
    _ ≤ ∑ i ∈ F, volume.real (arc p i) := measureReal_biUnion_finset_le F (arc p)
    _ = F.card * width p := by simp only [arc_length hp,sum_const,nsmul_eq_mul]
    _ ≤ ((b-a)/log p+3)*width p := mul_le_mul_of_nonneg_right hf (width_bounds hp).1.le
    _ = _ := by unfold mass;ring

theorem triple_length {A B C D : Set ℝ} (hb : MeasurableSet B) (hc : MeasurableSet C)
    (hd : volume D ≠ ⊤) (ha : A ⊆ D) (hb' : B ⊆ D) (hc' : C ⊆ D)
    (h : Disjoint (A ∩ B) C) :
    volume.real A + volume.real B + volume.real C ≤ 2 * volume.real D := by
  have ht := measure_ne_top_of_subset ha hd
  have hu := measure_ne_top_of_subset hb' hd
  have hv := measure_ne_top_of_subset hc' hd
  have hw := measure_ne_top_of_subset (Set.inter_subset_left (s := A) (t := B)) ht
  have h1 := measureReal_mono (Set.union_subset ha hb') hd
  have h2 := measureReal_mono (Set.union_subset ((Set.inter_subset_left (t := B)).trans ha) hc') hd
  rw [measureReal_union h hc hw hv] at h2
  linarith [measureReal_union_add_inter hb ht hu]

theorem shift_length (a : ℝ) (S : Set ℝ) :
    volume.real ((fun z => z+a) ⁻¹' S) = volume.real S := by
  rw [measureReal_def,measureReal_def,measure_preimage_add_right]

end MaxOrder.Doubles
