module

public import SpectrumPassData

/-! The two record starts immediately before the visit to y force the tabulated cost. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Many.Orbit
open Data

variable {D : Data} {v : ℝ} (A : Orbit D v)

theorem compare_rows {i j : ℝ} (hi : i ∈ D.I) (hj : j ∈ D.I) (hl : j ≤ i) (m : ℤ) : A.U i m*D.M j ≤ A.U j m*D.M i := by
  apply sub_nonpos.mp
  apply A.invariant (fun n => A.U i n*D.M j-A.U j n*D.M i) (D.M j)
    (fun n => (sub_le_self _ (mul_nonneg (A.nonneg hj n) (mp hi).le)).trans
      (mul_le_of_le_one_left (mp hj).le (A.up hi n))) _ m
  intro n
  have hh : (A.T n-i)*D.M j ≤ (A.T n-j)*D.M i := by
    apply le_of_mul_le_mul_right _ D.wp
    rw [mul_assoc,mul_assoc,mul_comm _ D.W,mul_comm (D.M i) D.W,D.id_m,D.id_m]
    linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr (A.cap n))]
  rw [sub_mul,mul_right_comm,mul_right_comm (A.U j _),(A.scores i hi n).2,
    sub_le_iff_le_add,max_mul_of_nonneg _ _ (mp hj).le]
  apply max_le
  · linarith only [le_max_left (A.U i n*D.M j-A.U j n*D.M i) 0,
      mul_le_mul_of_nonneg_right (A.prior hj n) (mp hi).le]
  linarith only [le_max_right (A.U i n*D.M j-A.U j n*D.M i) 0,hh,
    mul_le_mul_of_nonneg_right (A.last hj n) (mp hi).le]


end Sumsets.Spectra.Many.Orbit

namespace Sumsets.Spectra.Three.Drive
open Sumsets.Spectra.Many Family

variable {F : Family} {d c θ v : ℝ} {n : ℕ}
variable (H : Drive F d c θ n) (A : Orbit H.book v)

/-- The envelope at the smaller prescribed value bounds the one at the last argument. -/
theorem carry (h : A.U F.y 0 = H.book.a F.y) : A.heightAt F.z 0 ≤ F.g := by
  have e := A.compare_rows H.hz H.hy H.yz.le 0
  rw [h, ← cut_eq H.hy] at e
  rw [Orbit.heightAt,A.at_zero,mul_one,← H.mid_scale]
  exact le_of_mul_le_mul_right (by linarith only [e]) (Data.mp H.hy)

theorem lower_jump (m : ℤ) :
    F.x*A.time m + F.a*A.time (m+1) ≤ A.T m*A.time m := by
  have hh := A.main m
  change F.x+H.book.a F.x*A.L m ≤ A.T m at hh
  rw [H.ax] at hh
  rw [A.step]
  linarith only [mul_le_mul_of_nonneg_right hh (A.positive m).le]

theorem previous (h : A.U F.y 0 = H.book.a F.y) (m : ℤ) (hm : m < 0) :
    F.a*A.time (m+1) - F.b ≤ A.time m := by
  have hx : Monotone (A.heightAt F.y) := by
    apply monotone_int_of_le_succ
    intro j
    rw [A.next_height H.hy]
    exact le_max_left _ _
  have hy := hx (show m+1 ≤ 0 by omega)
  rw [A.next_height H.hy] at hy
  have h' := (le_max_right _ _).trans hy
  rw [Orbit.heightAt,h,A.at_zero,H.ay,mul_one,y] at h'
  linarith only [h',H.lower_jump A m]

theorem spent (m : ℤ) :
    A.time m * (A.S m+F.x-1) ≤ A.time (m+1) * (A.S (m+1)-F.a) := by
  have e := A.next_length m
  unfold Orbit.lengthAt at e
  linarith only [e,H.lower_jump A m]

theorem initial (h : A.U F.y 0 = H.book.a F.y) : F.σ ≤ A.S 0 := by
  have hp := H.previous A h (-1) (by decide)
  have hq := H.previous A h (-2) (by decide)
  have h₁ := H.spent A (-1)
  have h₂ := H.spent A (-2)
  have hb := mul_le_mul_of_nonneg_left (A.basal (-2)) (A.positive (-2)).le
  have hb' : cost F.x F.a F.W = H.book.base := by
    change cost F.x F.a F.W = cost F.x (H.book.a F.x) F.W
    rw [H.ax]
  rw [← hb'] at hb
  norm_num [A.at_zero] at hp hq h₁ h₂
  rcases H.family with rfl|rfl <;>
    norm_num [first,second,cost] at hp hq h₁ h₂ hb ⊢ <;>
    linarith only [hp,hq,h₁,h₂,hb]

end Sumsets.Spectra.Three.Drive
