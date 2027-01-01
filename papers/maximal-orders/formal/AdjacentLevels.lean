module

public import DualGap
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

variable {R Z B δ ε : ℝ}

theorem base_size (s : Scale R Z B δ ε) (hr : 4^100 ≤ R) :
    8*R^3+10 ≤ √Z := by
  have he := pow_div_factorial_le_exp R s.rpos.le 8
  rw [← s.hz] at he
  norm_num [Nat.factorial] at he
  have hl : 100000 ≤ R := le_trans (by norm_num) hr
  have h1 : 10 ≤ R^3 := by linarith [s.log_size]
  have h2 : 10000000000 ≤ R^2 := by nlinarith
  have h3 : 100*R^6 ≤ Z := by
    linarith [mul_le_mul_of_nonneg_right h2 (show 0 ≤ R^6 by positivity),s.zpos]
  have h4 : (8*R^3+10)^2 ≤ Z := by
    nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ 8*R^3+10)
      (by linarith : 8*R^3+10 ≤ 10*R^3) 2]
  nlinarith [sq_sqrt s.zpos.le,Real.sqrt_nonneg Z]

structure Center (R Z : ℝ) (j : ℕ) (a : ℝ) : Prop where
  jlo : 2 ≤ j
  jhi : (j:ℝ) ≤ Z
  lo : R^3 ≤ a
  hi : a ≤ Z
  eq : (j:ℝ) * a = Z + log a
  ap : Z/j ≤ a
  ap' : a ≤ Z/j+1/8

theorem center (s : Scale R Z B δ ε) (hr : 4^100 ≤ R) {j : ℕ}
    (hj : √Z-1 ≤ j) (hj' : (j:ℝ) ≤ √Z+1) : ∃ a, Center R Z j a := by
  have h0 := base_size s hr
  have hh := s.log_size
  have hbig : 100 ≤ R := s.hr
  have h2 : (2:ℝ) ≤ j := by linarith
  have hz : 100 ≤ Z := by linarith [s.zsize]
  have hj0 : (0:ℝ)<j := by linarith
  have hq := sq_sqrt s.zpos.le
  have hu : (j:ℝ) ≤ Z := by nlinarith
  have hl : R^3 ≤ Z/j := by
    rw [le_div_iff₀ hj0]
    have h4 : R^3 ≤ √Z/2 := by linarith
    have h5 : (j:ℝ) ≤ 2*√Z := by linarith
    nlinarith [mul_le_mul h4 h5 hj0.le (by linarith : 0 ≤ √Z/2)]
  have ht : Z/j+1/8 ≤ Z := by
    have ht' : Z/j ≤ Z/2 := by gcongr
    linarith
  let f := fun x : ℝ => (j:ℝ)*x - log x
  have hc : ContinuousOn f (Set.Icc (Z/j) (Z/j+1/8)) := by
    exact (continuous_const.mul continuous_id).continuousOn.sub
      (continuousOn_log.mono (fun x hx => show x ≠ 0 by linarith [hx.1]))
  have he : f (Z/j) ≤ Z := by
    unfold f
    rw [mul_div_cancel₀ _ hj0.ne']
    linarith [log_nonneg (by linarith : 1 ≤ Z/j)]
  have hf : Z ≤ f (Z/j+1/8) := by
    unfold f
    rw [mul_add,mul_div_cancel₀ _ hj0.ne']
    have h6 := log_le_log (show 0 < Z/j+1/8 by linarith) ht
    rw [s.zlog] at h6
    linarith
  obtain ⟨a,ha,ha'⟩ := intermediate_value_Icc (by linarith) hc (show
    Z ∈ Set.Icc (f (Z/j)) (f (Z/j+1/8)) from ⟨he,hf⟩)
  unfold f at ha'
  exact ⟨a,by exact_mod_cast h2,hu,hl.trans ha.1,ha.2.trans ht,by linarith,ha.1,ha.2⟩

theorem adjacent (s : Scale R Z B δ ε) (hr : 4^100 ≤ R) :
    ∃ j a b, Center R Z j a ∧ Center R Z (j+1) b ∧ 1/4 ≤ a-b ∧ a-b ≤ 3 := by
  let j := ⌊√Z⌋₊
  have h1 : (j:ℝ) ≤ √Z := Nat.floor_le (sqrt_nonneg _)
  have h2 : √Z < (j:ℝ)+1 := Nat.lt_floor_add_one _
  obtain ⟨a,ha⟩ := center s hr (j := j) (by linarith) (by linarith)
  obtain ⟨b,hb⟩ := center s hr (j := j+1) (by push_cast; linarith) (by push_cast; linarith)
  refine ⟨j,a,b,ha,hb,?_⟩
  have hj : (2:ℝ) ≤ j := by exact_mod_cast ha.jlo
  have hj0 : (0:ℝ)<j := by linarith
  have hz := sq_sqrt s.zpos.le
  have hd : Z/j-Z/((j:ℝ)+1) = Z/((j:ℝ)*(j+1)) := by field_simp; ring
  have hlo : 1/2 ≤ Z/((j:ℝ)*(j+1)) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hhi : Z/((j:ℝ)*(j+1)) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sqrt_nonneg Z]
  have hb1 := hb.ap
  have hb2 := hb.ap'
  push_cast at hb1 hb2
  constructor <;> linarith [ha.ap,ha.ap']

end MaxOrder.Packing
