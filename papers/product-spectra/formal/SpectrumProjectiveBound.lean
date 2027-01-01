module

public import SpectrumTwoHeights

/-! The power saves one copy of the large scalar height. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {K : Type*} [Field K] [Height.AdmissibleAbsValues K]

open Height

/-- Solve a two-power relation projectively. Only one large input remains. -/
theorem solve_height {x y a b r : K} (ha : a ≠ 0) (h : a*x+b*y = r) :
    logHeight ![x,y,1] ≤ logHeight₁ y + wt K +
      2*logHeight₁ a + logHeight₁ b + logHeight₁ r := by
  let M : Fin 3 × Fin 2 → K := fun p => ![![-b,r],![a,0],![0,a]] p.1 p.2
  have he : (fun j => ∑ i, M (j,i) * ![y,1] i) = a • ![x,y,1] := by
    ext j
    fin_cases j <;> simp [M]
    rw [← h]
    ring
  have hm := tuple_height M
  conv_rhs at hm => simp [M,Fintype.sum_prod_type,Fin.sum_univ_succ]
  have ht := logHeight_linearMap_apply_le M ![y,1]
  rw [he,logHeight_smul_eq_logHeight _ ha,Nat.card_eq_fintype_card,Fintype.card_fin,
    ← logHeight₁_eq_logHeight] at ht
  push_cast at ht
  have hl := log_two K
  unfold wt at *
  linarith only [hm,ht,hl]

theorem power_height [CharZero K] {x y a b r : K} {m : ℕ} (hp : (x+2)*(y+2) = 18)
    (ha : a ≠ 0) (he : a*x^m + b*y^m = r) :
    m*logHeight₁ y ≤ (30*m+1)*wt K + 2*logHeight₁ a + logHeight₁ b + logHeight₁ r := by
  have hh := solve_height ha he
  have hh' : ![x^m,y^m,(1:K)] = ![x,y,1]^m := by
    ext i
    fin_cases i <;> simp
  rw [hh',logHeight_pow,logHeight₁_pow] at hh
  have h₀ := mul_le_mul_of_nonneg_left (double_height hp) (Nat.cast_nonneg m (α:=ℝ))
  linarith only [hh,h₀]

end Sumsets.Spectra.IntegerFamily
