module

public import SpectrumSmallHeight

/-! Matrix estimates use only pointwise products and one linear-map height bound. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {K : Type*} [Field K] [Height.AdmissibleAbsValues K]

open Height

theorem height_product {ι α : Type*} [Finite ι] (x : α → ι → K) (s : Finset α) :
    logHeight (∏ i ∈ s, x i) ≤ ∑ i ∈ s, logHeight (x i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s h ih =>
    rw [Finset.prod_insert h,Finset.sum_insert h]
    exact (logHeight_mul_le _ _).trans (add_le_add_right ih _)

/-- Bound projective height by the sum of scalar heights. -/
theorem tuple_height {ι : Type*} [Fintype ι] (x : ι → K) :
    logHeight x ≤ ∑ i, logHeight₁ (x i) := by
  classical
  let f (i j : ι) := if i = j then x i else 1
  have he : ∏ i, f i = x := by
    ext j
    simp [Finset.prod_apply,f]
  refine (he ▸ height_product f Finset.univ : logHeight x ≤ _).trans ?_
  apply Finset.sum_le_sum
  intro i _
  let g (j : ι) : Fin 2 := if i = j then 0 else 1
  have h : ![x i, (1:K)] ∘ g = f i := by
    ext j
    by_cases hij : i = j <;> simp [f,g,hij]
  rw [← h,logHeight₁_eq_logHeight]
  exact logHeight_comp_le g _

/-- Translate both coordinates of the pair at a fixed cost. -/
theorem translate_height (x y : K) :
    logHeight ![y+2,x+2] ≤ logHeight ![x,y,1] + 6*wt K := by
  let A : Fin 2 × Fin 3 → K := fun p => ![![0,1,2],![1,0,2]] p.1 p.2
  have he : (fun j => ∑ i, A (j,i) * ![x,y,1] i) = ![y+2,x+2] := by
    ext j
    fin_cases j <;> simp [A,Fin.sum_univ_succ]
  have ha := tuple_height A
  conv_rhs at ha => simp [A,Fintype.sum_prod_type,Fin.sum_univ_succ]
  have ht := logHeight_linearMap_apply_le A ![x,y,1]
  rw [he,Nat.card_eq_fintype_card,Fintype.card_fin] at ht
  push_cast at ht
  have hb := small_height K 2
  norm_num at hb
  have hc := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)) (wt_nonneg K)
  unfold wt at *
  linarith only [ht,ha,hb,hc]

end Sumsets.Spectra.IntegerFamily
