module

public import SpectrumHeightsQuestion
public import SpectrumSmallHeight

/-! The relative height of a rational number in an arbitrary number field. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.AllRoots
open Polynomial Height NumberField

variable {K : Type*} [Field K] [NumberField K]

theorem two_sup (f : Fin 2 → ℝ) : (⨆ i, f i) = max (f 0) (f 1) := by
  apply le_antisymm
  · refine ciSup_le (fun i => ?_)
    fin_cases i <;> simp
  exact max_le (Finite.le_ciSup f 0) (Finite.le_ciSup f 1)

theorem finite_factor (v : FinitePlace K) (q : ℚ) :
    (⨆ i, v (![ (q.num:K), q.den] i)) = 1 := by
  have hv : IsNonarchimedean (v ·) := v.add_le
  have hi (n : ℤ) : v n ≤ 1 :=
    hv.apply_intCast_le_one (map_zero_le v 1) (map_one v) (map_neg_eq_map v)
  rw [two_sup]
  change max (v (q.num:K)) (v (q.den:K)) = 1
  obtain ⟨x,y,h⟩ := q.isCoprime_num_den
  have hb : (x:K)*q.num+(y:K)*q.den = 1 := by exact_mod_cast h
  have he := v.add_le ((x:K)*q.num) ((y:K)*q.den)
  rw [hb,map_one,map_mul,map_mul] at he
  exact le_antisymm (max_le (hi _) (by simpa using hi q.den)) (he.trans
    (max_le_max (mul_le_of_le_one_left (apply_nonneg _ _) (hi _))
      (mul_le_of_le_one_left (apply_nonneg _ _) (hi _))))

omit [NumberField K] in
theorem infinite_factor (v : InfinitePlace K) (q : ℚ) :
    (⨆ i, v (![(q.num:K), q.den] i)) = mulHeight₁ q := by
  rw [two_sup]
  change max (v (q.num:K)) (v (q.den:K)) = _
  rw [v.map_intCast,v.map_natCast,Rat.mulHeight₁_eq_max]
  simp [Int.norm_eq_abs]

theorem cast_mul (K : Type*) [Field K] [NumberField K] (q : ℚ) :
    mulHeight₁ (q:K) = mulHeight₁ q ^ Module.finrank ℚ K := by
  have hn : ![(q.num:K), q.den] ≠ 0 := by
    intro he
    have hd : (q.den:K) = 0 := congrFun he 1
    exact q.den_nz (by exact_mod_cast hd)
  rw [Rat.cast_def,mulHeight₁_div_eq_mulHeight,NumberField.mulHeight_eq hn]
  simp_rw [infinite_factor,finite_factor]
  simp [Finset.prod_pow_eq_pow_sum,InfinitePlace.sum_mult_eq]

theorem cast_log (K : Type*) [Field K] [NumberField K] (q : ℚ) :
    logHeight₁ (q:K) = logHeight₁ q * wt K := by
  rw [logHeight₁_eq_log_mulHeight₁,cast_mul,Real.log_pow,logHeight₁_eq_log_mulHeight₁,
    wt,totalWeight_eq_finrank,mul_comm]

end Sumsets.Spectra.IntegerFamily.AllRoots
