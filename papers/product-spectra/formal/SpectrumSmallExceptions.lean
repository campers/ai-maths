module

public import SpectrumExceptionalParameter

/-! One uniform bound for both families of exceptional integer inputs. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.AllRoots
open Polynomial

theorem small_exceptions : SmallExceptions := by
  classical
  let S := {z : ℂ | (minpoly ℚ z).natDegree ≤ 2 ∧
    ∃ N m : ℕ, rangeOf N m ∧
      let c : ℚ := 36/((N:ℚ)-6)
      ∃ a b r : ℚ, branches a b r c m ∧ aeval z (equation a b r c m) = 0}
  have hf : S.Finite := small_roots
  let R := hf.toFinset
  refine ⟨R.card*3,?_⟩
  intro m
  let A := R.biUnion (candidates m)
  have ha : A.card ≤ R.card*3 := by
    refine Finset.card_biUnion_le.trans ?_
    simpa using Finset.sum_le_sum (s:=R) (fun z _ => candidates_size m z)
  let F := fun i : ℕ => (i:ℂ)-6
  let E := (Finset.Iic ⌊500000*(414/95:ℝ)^m⌋₊).filter (fun i => F i ∈ A)
  have he : E.card ≤ A.card := by
    apply Finset.card_le_card_of_injOn F
    · exact fun i hi => (Finset.mem_filter.mp hi).2
    intro i _ j _ h
    exact Nat.cast_injective (sub_left_inj.mp h : (i:ℂ) = j)
  refine ⟨E,he.trans ha,?_⟩
  intro N h hn c a b r hb z hz
  by_contra! hd
  have hR : z ∈ R :=
    hf.mem_toFinset.mpr ⟨hd,N,m,h,a,b,r,hb,hz⟩
  exact hn (Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (Nat.le_floor h.2.2),
    Finset.mem_biUnion.mpr ⟨z,hR,candidate h rfl hb hz⟩⟩)

end Sumsets.Spectra.IntegerFamily.AllRoots
