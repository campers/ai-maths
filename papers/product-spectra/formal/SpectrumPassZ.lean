module

public import SpectrumPassXY

/-! Append one last jump. It lands exactly on the third floor. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Three
open Sumsets.Spectra.Many Family

variable {F : Family} {d c θ : ℝ} {n k : ℕ}

namespace Drive

variable (H : Drive F d c θ n)
include H

omit H in
@[expose] def last (F : Family) (d θ : ℝ) (n : ℕ) : Entry :=
  ⟨F.endRatio d θ n * F.Q d θ n, F.S d θ n * (F.endRatio d θ n * F.Q d θ n),fun i =>
    max ((F.here d θ n).V i) (F.T d θ n*F.Q d θ n-i*F.Q d θ n)⟩

theorem to_last : Step H.book d F.edge (F.here d θ n) (last F d θ n) := by
  obtain ⟨hu,hl,hw,hs⟩ := H.jump le_rfl (le_refl F.edge)
  refine ⟨F.T d θ n*F.Q d θ n,H.pp n,hu,hl,hw,mul_le_mul_of_nonneg_right H.expands.le (H.pp n).le,
    H.floor le_rfl,hs,?_,fun i _ => rfl⟩
  change F.S d θ n * (F.endRatio d θ n * F.Q d θ n) =
    F.S d θ n * F.Q d θ n + F.T d θ n * F.Q d θ n-F.Q d θ n
  linarith only [congrArg (fun w => w*F.Q d θ n) H.last_cost]

theorem at_z : (last F d θ n).V F.z = H.book.a F.z * (last F d θ n).p := by
  simp only [last,H.z_at,H.az]
  have he : F.T d θ n*F.Q d θ n-F.z*F.Q d θ n = c*(F.endRatio d θ n*F.Q d θ n) := by
    rw [← mul_assoc,H.bill,sub_mul]
  rw [he,max_eq_right H.endpoint.le]

theorem floor_last : (last F d θ n).floors H.book := by
  intro i hi
  rcases H.split hi with rfl|rfl|rfl
  · rw [H.ax]
    apply le_trans _ (le_max_right _ _)
    change F.a*(F.endRatio d θ n * F.Q d θ n) ≤ _
    linarith only [mul_le_mul_of_nonneg_right H.cover_x (H.pp n).le]
  · rw [H.ay]
    apply le_trans _ (le_max_right _ _)
    change F.b*(F.endRatio d θ n * F.Q d θ n) ≤ _
    linarith only [mul_le_mul_of_nonneg_right H.cover_y (H.pp n).le]
  exact H.at_z.ge

theorem visit_z : Trip H.book d F.z := by
  have hc := ((H.start_chain le_rfl).join (H.run le_rfl le_rfl)).snoc H.to_last
  apply hc.last_visit H.hz H.pz (cut_pos H.hy H.py) H.starts (mul_pos H.rp (H.pp n))
    _ _ H.floor_last H.at_z ⟨F.T d θ n,H.final_permit,(H.right_budget _).le⟩
  · apply le_of_mul_le_mul_left _ (Data.mp H.hz)
    rw [H.mid_scale,← mul_assoc,cut_eq H.hz,H.az]
    exact H.endpoint.le
  apply le_trans _ H.length_limit
  apply le_of_mul_le_mul_left _ (Data.mp H.hz)
  rw [← mul_assoc,cut_eq H.hz,H.az,mul_left_comm (H.book.M F.z),H.mid_scale]
  change c*(F.endRatio d θ n*F.Q d θ n) ≤ _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (H.covered le_rfl) H.rp.le

end Drive
end Sumsets.Spectra.Three
