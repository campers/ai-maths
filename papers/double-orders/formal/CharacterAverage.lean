module

public import PrimeFrequencies
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public noncomputable section

/-!
# Averaging a finite collection of frequencies along a line

The starting point may depend on the interval length. The measure on each
circle has mass one, as in Mathlib's Fourier theory of the unit torus.
-/

namespace MaxOrder
open MeasureTheory UnitAddTorus Filter Topology
open scoped Real

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {ι : Type*} [Fintype ι] {v : ι → ℝ}

def flow (v : ι → ℝ) (t : ℝ) : UnitAddTorus ι := fun i ↦ ↑(v i * t)

omit [Fintype ι] in
@[fun_prop] theorem continuous_flow : Continuous (flow v) := by
  exact continuous_pi fun i ↦ (AddCircle.continuous_mk' 1).comp
    (continuous_const.mul continuous_id')

def average (v : ι → ℝ) (f : C(UnitAddTorus ι, ℂ)) (a t : ℝ) : ℂ :=
  (∫ z in a..(a+t), f (flow v z)) / (t : ℂ)

lemma frequency_ne (hv : LinearIndependent ℚ v) {k : ι → ℤ} (hk : k ≠ 0) :
    ∑ i, (k i : ℝ) * v i ≠ 0 := by
  intro he
  have he' : ∑ i, (k i : ℚ) • v i = 0 := by
    simpa [Rat.smul_def] using he
  apply hk
  funext i
  have h := Fintype.linearIndependent_iff.mp hv (fun i ↦ (k i : ℚ)) he' i
  exact_mod_cast h

lemma on_flow (k : ι → ℤ) (t : ℝ) :
    mFourier k (flow v t) =
      Complex.exp (↑(2 * π * ∑ i, (k i : ℝ) * v i) * Complex.I * (t : ℂ)) := by
  simp only [mFourier, ContinuousMap.coe_mk, flow, AddCircle.fourier_coe_apply,
    Complex.ofReal_mul, Complex.ofReal_one, div_one, Complex.ofReal_sum,
    Finset.mul_sum, Finset.sum_mul, Complex.ofReal_intCast, Complex.ofReal_ofNat,
    Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  congr 1
  ring

lemma character_haar_zero (k : ι → ℤ) (hk : k ≠ 0) :
    (∫ x, mFourier k x) = 0 := by
  classical
  have he := (orthonormal_iff_ite.mp (orthonormal_mFourier (d := ι))) 0 k
  simpa only [MeasureTheory.ContinuousMap.inner_toLp, mFourier_zero,
    one_apply, map_one, mul_one, eq_false_intro
    (Ne.symm hk), ite_false] using! he

lemma oscillation (w : ℝ) (hw : w ≠ 0) (a : ℝ → ℝ) :
    Tendsto (fun t : ℝ ↦ (∫ z in a t..(a t+t),
      Complex.exp (w * Complex.I * (z : ℂ))) / (t : ℂ)) atTop (𝓝 0) := by
  have hn : (w : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hw) Complex.I_ne_zero
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds (x := 2 / ‖(w : ℂ) * Complex.I‖) |>.div_atTop tendsto_id)
    (.of_forall fun t ↦ norm_nonneg _) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hu (x : ℝ) : ‖Complex.exp (w * Complex.I * (x : ℂ))‖ = 1 := by
    rw [mul_right_comm, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  rw [integral_exp_mul_complex hn, norm_div, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos ht]
  apply div_le_div_of_nonneg_right _ ht.le
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  exact (norm_sub_le ..).trans (by rw [hu, hu]; norm_num)

lemma character_average (hv : LinearIndependent ℚ v) (a : ℝ → ℝ) (k : ι → ℤ) :
    Tendsto (fun t ↦ average v (mFourier k) (a t) t)
        atTop (𝓝 (∫ x, mFourier k x)) := by
  by_cases hk : k = 0
  · subst k
    rw [mFourier_zero]
    simp only [one_apply, integral_const, probReal_univ, one_smul]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simp [average, intervalIntegral.integral_const, Complex.real_smul, ht.ne']
  · rw [character_haar_zero k hk]
    simp only [average, on_flow]
    apply oscillation
    exact mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) (frequency_ne hv hk)

end MaxOrder
