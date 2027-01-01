module

public import SpectrumHistory

/-! Two geometric sums absorb all possible jump sizes and gaps. No discretisation of the ratio sequence is needed. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.History
open Sumsets.Back MeasureTheory.Measure

variable {d l η A C B X R H Y z : ℝ} {q r : ℚ} {ε : ℝ≥0∞} {n : ℕ}

structure Grid (l η : ℝ) where
  R : ℝ
  H : ℝ
  low : 1 < l
  pos : 0 < η
  step : 1 < R
  base : 1 ≤ H
  radix : 2 ≤ R^η
  margin : 8*(1+4*R^2)*R ≤ H^((l-1)*η)

namespace Grid

theorem exists_grid (hl : 1 < l) (he : 0 < η) : Nonempty (Grid l η) := by
  obtain ⟨R,hr,hR⟩ := ((eventually_gt_atTop 1).and
    ((tendsto_rpow_atTop he).eventually (eventually_ge_atTop 2))).exists
  obtain ⟨H,hh,hH⟩ := ((eventually_ge_atTop 1).and
    ((tendsto_rpow_atTop (mul_pos (sub_pos.mpr hl) he)).eventually
      (eventually_ge_atTop (8*(1+4*R^2)*R)))).exists
  exact ⟨⟨R,H,hl,he,hr,hh,hR,hH⟩⟩

variable (g : Grid l η)
@[expose] def endAt (Y : ℝ) (j : ℕ) := g.R^j * Y^l
@[expose] def nextAt (Y : ℝ) (j k : ℕ) := g.R^k * g.endAt Y j

theorem first (hY : g.H ≤ Y) (j : ℕ) : Y ≤ g.endAt Y j := by
  have hy := g.base.trans hY
  exact (Real.self_le_rpow_of_one_le hy g.low.le).trans
    (le_mul_of_one_le_left (Real.rpow_nonneg (zero_le_one.trans hy) _)
      (one_le_pow₀ g.step.le))

theorem second (hY : g.H ≤ Y) (j k : ℕ) : g.endAt Y j ≤ g.nextAt Y j k :=
  le_mul_of_one_le_left ((zero_le_one.trans g.base).trans (hY.trans (g.first hY j)))
    (one_le_pow₀ g.step.le)

theorem bin (hB : Y^l ≤ B) (hY : g.H ≤ Y) (hX : B ≤ X) :
    ∃ j k : ℕ, g.endAt Y j ≤ B ∧ B ≤ g.R*g.endAt Y j ∧
      g.nextAt Y j k ≤ X ∧ X ≤ g.R*g.nextAt Y j k := by
  have hp := zero_lt_one.trans_le (g.base.trans hY)
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near ((one_le_div (by positivity)).mpr hB) g.step
  have h₁ : g.endAt Y j ≤ B := (le_div_iff₀ (by positivity)).mp hj
  have h₂ := hp.trans_le (g.first hY j)
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near ((one_le_div h₂).mpr (h₁.trans hX)) g.step
  refine ⟨j,k,h₁,?_,(le_div_iff₀ h₂).mp hk,?_⟩
  · unfold endAt
    rw [← mul_assoc,← pow_succ']
    exact ((div_lt_iff₀ (by positivity)).mp hj').le
  unfold nextAt
  rw [← mul_assoc,← pow_succ']
  exact ((div_lt_iff₀ h₂).mp hk').le

theorem saving (hY : g.H ≤ Y) (j k : ℕ) :
    8*(1+4*g.R^2)*g.R * Y^η * 2^j * 2^k ≤ (g.nextAt Y j k)^η := by
  have hp := zero_lt_one.trans_le (g.base.trans hY)
  have hr := zero_lt_one.trans g.step
  have hm := g.margin.trans (Real.rpow_le_rpow (zero_le_one.trans g.base) hY
    (mul_pos (sub_pos.mpr g.low) g.pos).le)
  have hu (i : ℕ) : (2:ℝ)^i ≤ (g.R^i)^η := by
    rw [← Real.rpow_natCast_mul hr.le,mul_comm,Real.rpow_mul_natCast hr.le]
    exact pow_le_pow_left₀ (by norm_num) g.radix i
  apply le_trans (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hm
    (by positivity : 0 ≤ Y^η)) (hu j) (by positivity) (by positivity))
    (hu k) (by positivity) (by positivity))
  rw [← Real.rpow_add hp,show (l-1)*η+η = l*η by ring,Real.rpow_mul hp.le]
  unfold nextAt endAt
  rw [Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow (by positivity) (by positivity)]
  exact le_of_eq (by ring)

theorem charge (hY : g.H ≤ Y) (j k : ℕ) (hB : B = g.endAt Y j)
    (hX : X = g.nextAt Y j k) (hc : 0 ≤ C) (n : ℕ) :
    (1+4*g.R^2)*X^2/(Y*B) * ((1/2)^n * (C*(g.R*B)/Y/(X^2*X^η))) ≤
      (1/2)^(j+1)*((1/2)^(k+1)*((1/2)^(n+1)*(C/(Y^2*Y^η)))) := by
  have hp := zero_lt_one.trans_le (g.base.trans hY)
  have hb : 0 < B := hB.symm ▸ hp.trans_le (g.first hY j)
  have hx : 0 < X := hX.symm ▸ (hp.trans_le (g.first hY j)).trans_le (g.second hY j k)
  have hs := g.saving hY j k
  rw [← hX] at hs
  simp only [pow_succ ((1:ℝ)/2) j,pow_succ ((1:ℝ)/2) k,pow_succ ((1:ℝ)/2) n,div_pow,one_pow]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hs hc]

end Grid
end Sumsets.Spectra.History
