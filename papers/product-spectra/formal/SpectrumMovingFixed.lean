module

public import SpectrumWidthQuestion
public import SpectrumIntervalSplit

/-! The displacement of each fixed point is a regular multiple of the change of reciprocal dimension. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Intervals
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {N M A B d e c b x y t a : ℝ} {i j n m : ℕ}

@[expose] def invDiff (d : ℝ) := gap d/(d*second.D)
@[expose] def response (r : ℝ) :=
  2*alpha/(Real.sqrt ((separation+7/4*r)^2+4*alpha*r)+(separation+7/4*r))
@[expose] def H (d : ℝ) := response (invDiff d)
@[expose] def small (d : ℝ) := second.u-invDiff d*H d
@[expose] def big (d : ℝ) := peak+invDiff d*(7/4+H d)
@[expose] def leftBase (d : ℝ) := 1-invDiff d*H d/(second.u-3)
@[expose] def rightBase (d : ℝ) := 1+invDiff d*(7/4+H d)/(peak-3)
@[expose] def adjust (d : ℝ) := ((1-L₀)*(7/4+H d)-(2-second.σ))/(big d-5)

theorem sep_pos : 0 < separation := by norm_num [separation,peak,second]
theorem alpha_pos : 0 < alpha := by norm_num [alpha,second]
theorem eta_pos : 0 < eta := div_pos alpha_pos sep_pos
theorem ell_rho : 1 < second.ell/rho := by norm_num [rho,ell_value]
theorem small_rate : second.ell/rho^2 < 1 := by norm_num [rho,ell_value]

theorem response_pos (hx : 0 ≤ x) : 0 < response x := by
  have ha := alpha_pos
  have hb := sep_pos
  unfold response
  positivity

theorem response_eq (hx : 0 ≤ x) :
    response x * (separation+7/4*x+x*response x) = alpha := by
  let b := separation+7/4*x
  let t := Real.sqrt (b^2+4*alpha*x)
  have ha := alpha_pos
  have hb : 0 < b := by have := sep_pos;unfold b;positivity
  have hd : 0 < t+b := by unfold t; positivity
  have hq : t^2 = b^2+4*alpha*x := Real.sq_sqrt (by positivity)
  change 2*alpha/(t+b)*(b+x*(2*alpha/(t+b))) = alpha
  field_simp
  linear_combination -hq

theorem response_shift (hx : 0 ≤ x) :
    response x-eta = x*(-response x*(7/4+response x)/separation) := by
  unfold eta
  have hs := sep_pos
  field_simp
  linear_combination 4*response_eq hx

theorem move (hd : 1/6 < d) (he : d < second.D) :
    0 < invDiff d ∧ 0 < H d ∧ 5 < big d := by
  have hp : 0 < d := lt_trans (by norm_num) hd
  have hi := div_pos (sub_pos.mpr he) (mul_pos hp (hp.trans he))
  have hr := response_pos hi.le
  refine ⟨hi,hr,?_⟩
  exact lt_add_of_lt_of_nonneg (by norm_num [peak] : 5 < peak)
    (mul_nonneg hi.le (add_nonneg (by norm_num) hr.le))

theorem initial_diff (hd : 0 < d) :
    second.T d 1 0 = second.u+(2-second.σ)*invDiff d := by
  have he : 0 < second.D := by rw [fixed_data.1];norm_num
  rw [full_ratio,S,invDiff,gap]
  field_simp
  linear_combination -d*fixed_data.2.2.2

end Sumsets.Spectra.IntegerFamily.Intervals
