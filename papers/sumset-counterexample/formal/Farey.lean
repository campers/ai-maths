module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum

/-! Rational centres with a unimodular companion. The numerator of the
companion may be negative or its denominator zero. -/

public section
noncomputable section
open Set
namespace Sumsets

structure Node where
  p : ℤ
  q : ℕ
  a : ℤ
  b : ℕ
  pos : 0 < q
  le : b ≤ q
  det : |a * q - p * b| = 1

namespace Node

@[expose] def root : Node := ⟨0, 1, 1, 0, by decide, by decide, by decide⟩

variable (c : Node)

abbrev Q : ℝ := c.q
@[expose] def x : ℝ := c.p / c.Q

theorem one : 1 ≤ c.Q := by exact_mod_cast c.pos
theorem positive : 0 < c.Q := zero_lt_one.trans_le c.one

theorem det_real : |(c.a : ℝ) * c.Q - c.p * c.b| = 1 := by
  unfold Q
  exact_mod_cast c.det

variable {w : ℝ}
@[expose] def band (w : ℝ) : Set ℝ := Metric.closedBall c.x (1 / (64 * c.Q ^ w))

theorem band_iff {z : ℝ} : z ∈ c.band w ↔ |z - c.x| ≤ 1 / (64 * c.Q ^ w) := by
  rw [band, Metric.mem_closedBall, Real.dist_eq]

abbrev Param := ↥(Ico (0 : ℝ) 1)

theorem unit_bound (u v : Param) : |u.val - v.val| ≤ 1 := by
  rw [abs_sub_le_iff]
  constructor <;> linarith only [u.prop.1, u.prop.2, v.prop.1, v.prop.2]

end Node
end Sumsets
