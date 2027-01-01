module

public import SpectrumIntervalSplit

/-! Locate the unique crossing from one strict sign, with the first jump fixed. -/

public section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Intervals
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {N M A B d e c b x y t a θ φ : ℝ} {i j n m : ℕ}

theorem rate_before (hc : c ∈ rangeC) (he : θ ∈ unit)
    (hn : 1 ≤ n) (ht : 2 ≤ n ∨ θ = 1) (hd : d ∈ domain)
    (hr : residual c d θ n < 0) : delta n θ c < d := by
  have h : ContinuousOn (fun u => residual c u θ n) domain :=
    cont_residual continuousOn_id continuousOn_const (fun _ hv => hv) (fun _ _ => he)
      continuousOn_const n
  have hh : Icc second.low d ⊆ domain := Icc_subset_Icc_right hd.2
  obtain ⟨u,hu,hz⟩ := intermediate_value_Icc' hd.1 (h.mono hh)
    (show (0:ℝ) ∈ Icc (residual c d θ n) (residual c second.low θ n) from
      ⟨hr.le,(left_residual hc he hn ht).le⟩)
  rw [(show Cross c u θ n from ⟨hc,hh hu,he,hn,hz⟩).delta_eq]
  exact hu.2.lt_of_ne fun eq => hr.ne (by simpa only [eq] using hz)

theorem rate_after (hc : c ∈ rangeC) (he : θ ∈ unit)
    (hn : 1 ≤ n) (hd : d ∈ domain)
    (hr : 0 < residual c d θ n) : d < delta n θ c := by
  have h : ContinuousOn (fun u => residual c u θ n) domain :=
    cont_residual continuousOn_id continuousOn_const (fun _ hv => hv) (fun _ _ => he)
      continuousOn_const n
  have hh : Icc d second.D ⊆ domain := Icc_subset_Icc_left hd.1
  obtain ⟨u,hu,hz⟩ := intermediate_value_Icc' hd.2 (h.mono hh)
    (show (0:ℝ) ∈ Icc (residual c second.D θ n) (residual c d θ n) from
      ⟨(right_residual hc he n).le,hr.le⟩)
  rw [(show Cross c u θ n from ⟨hc,hh hu,he,hn,hz⟩).delta_eq]
  exact hu.1.lt_of_ne fun eq => hr.ne (by simpa only [eq] using hz.symm)

theorem time_order (hd : d ∈ domain) (hg : e ∈ domain)
    (he : θ ∈ unit) (hde : d ≤ e) (n : ℕ) :
    second.Q e θ n ≤ second.Q d θ n := by
  rcases hde.eq_or_lt with rfl|hlt
  · exact le_rfl
  induction n with
  | zero => simp [Q]
  | succ k ih =>
    rw [Q,Q]
    exact mul_le_mul ih (len_mono.monotone (compared hd hg he he hlt le_rfl k).2)
      (lp hg he k).le (qp hd he k).le

end Sumsets.Spectra.IntegerFamily.Intervals
