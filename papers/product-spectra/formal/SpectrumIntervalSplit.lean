module

public import SpectrumIntervalEdge

/-! The positive lengths and the maximal and partial trajectories on the two intervals. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Intervals
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {N M A B d e c b x y t a : ℝ} {i j n m : ℕ}

theorem first_lt (hn : 2 ≤ n) : start n < finish n := by
  have h := first_edge hn
  have g := last_edge hn
  by_contra! hle
  have hu := (error_strict (by omega : 1 ≤ n) (b:=1) zero_le_one).monotoneOn g.1 h.1 hle
  rw [edge_zero h,errorAt,sub_nonpos,exact_time g.1 g.2.1,g.2.2] at hu
  exact hu.not_gt (mul_lt_mul_of_pos_right ell_gt (g.2.1.pp n))

theorem last_lt (hn : 2 ≤ n) : finish n < start (n+1) := by
  have h := last_edge hn
  have g := first_edge (n:=n+1) (by omega)
  by_contra! hle
  have hl := (error_strict (by omega : 1 ≤ n+1) (b:=1) zero_le_one).monotoneOn g.1 h.1 hle
  rw [edge_zero g] at hl
  have hu : errorAt (n+1) second.ell (finish n) ≤ 0 := by
    have ht := time_upper h.2.1
    have hh : second.ell^(n+1) ≤ elapsed (n+1) 1 (cOf (finish n)) :=
      time_lower (standard (large h.1).1 (by omega : 1 ≤ n+1)).rate full_param _
    rw [errorAt,sub_nonpos,h.2.2]
    refine mul_le_mul_of_nonneg_left (ht.trans (le_trans ?_ hh)) ell_pos.le
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right (by rw [ell_value];norm_num) (pow_pos ell_pos _).le
  have H := full (by omega : 1 ≤ n+1) h.1 hl hu
  have hv := jump_over (drive_cross h.2.1 (large h.1).1).rate full_param
      (drive_cross h.2.1 (large h.1).1).beyond.le
  exact hv.not_ge (drive_cross H (large h.1).1).near.le

theorem regular_part (hn : 2 ≤ n) (h : N ∈ Icc (start n) (finish n)) :
    Drive second (dim N) (cOf N) 1 n := by
  have x := first_edge hn
  have y := last_edge hn
  have hu := x.1.trans h.1
  apply full (by omega : 1 ≤ n) hu
  · exact (edge_zero x).symm.trans_le ((error_strict (by omega) zero_le_one).monotoneOn x.1 hu h.1)
  exact ((error_strict (by omega) ell_pos.le).monotoneOn hu y.1 h.2).trans_eq (edge_zero y)

theorem transition_part (hn : 2 ≤ n) (h : N ∈ Ioo (finish n) (start (n+1))) :
    ∃ θ ∈ Ioo (0:ℝ) 1, Drive second (dim N) (cOf N) θ (n+1) := by
  have x := last_edge hn
  have y := first_edge (n:=n+1) (by omega)
  have hu := x.1.trans h.1.le
  have hl := (error_strict (by omega : 1 ≤ n) ell_pos.le) x.1 hu h.1
  have hr := (error_strict (by omega : 1 ≤ n+1) zero_le_one) hu y.1 h.2
  rw [edge_zero x,errorAt,sub_pos] at hl
  rw [edge_zero y,errorAt,sub_neg,one_mul] at hr
  have hc := large hu
  obtain ⟨θ,he,ht⟩ := transition hc.1 (by omega : 1 ≤ n) hl hr
  have hx := cross hc.1 (Ioo_subset_Icc_self he) (n:=n+1) (by omega) (Or.inl (by omega))
  have H := hx.drive (Or.inl (by omega)) he.1 (by rw [hc.2.2];exact ht.le)
    (by rw [hc.2.2,factor,ite_eq_right he.2.ne,one_mul];exact ht.ge)
  exact ⟨θ,he,by rwa [of_selected hu ⟨_,_,H⟩]⟩

theorem two_intervals : TwoIntervals :=
  fun _ h => ⟨fun _ ha _ => edge_iff h ha,first_lt h,last_lt h,
    fun _ hx => regular_part h hx,fun _ hx => transition_part h hx⟩

end Sumsets.Spectra.IntegerFamily.Intervals
