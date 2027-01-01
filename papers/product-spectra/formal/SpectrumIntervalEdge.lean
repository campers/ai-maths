module

public import SpectrumIntervalOrder

/-! The unique zero is defined using the geometric dimension itself. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Intervals
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

variable {N M A B d e c b x y t a : ℝ} {i j n m : ℕ}

theorem full (hn : 1 ≤ n) (h : 66822 ≤ N)
    (hl : 0 ≤ errorAt n 1 N) (hu : errorAt n second.ell N ≤ 0) :
    Drive second (dim N) (cOf N) 1 n := by
  have hc := large h
  rw [errorAt,one_mul,sub_nonneg] at hl
  rw [errorAt,sub_nonpos] at hu
  have H := (standard hc.1 hn).drive (Or.inr rfl) zero_lt_one
    (by rw [hc.2.2];exact hl) (by rw [hc.2.2,factor,ite_eq_left rfl];exact hu)
  rwa [of_selected h ⟨n,1,H⟩]

theorem exact_time (h : 66822 ≤ N) (H : Drive second (dim N) (cOf N) 1 n) :
    elapsed n 1 (cOf N) = second.Q (dim N) 1 n := by
  rw [elapsed,(drive_cross H (large h).1).delta_eq]

theorem edge_zero (h : edge n a N) : errorAt n a N = 0 := by
  rw [errorAt,exact_time h.1 h.2.1,sub_eq_zero]
  exact h.2.2

theorem edge_of_zero (hn : 1 ≤ n) (ha : a ∈ Icc 1 second.ell) (h : 66822 ≤ N)
    (he : errorAt n a N = 0) : edge n a N := by
  have hp : 0 ≤ elapsed n 1 (cOf N) := (qp (standard (large h).1 hn).rate full_param n).le
  have H := full hn h (by
    unfold errorAt at he ⊢
    linarith only [he,mul_le_mul_of_nonneg_right ha.1 hp]) (by
    unfold errorAt at he ⊢
    linarith only [he,mul_le_mul_of_nonneg_right ha.2 hp])
  rw [errorAt,exact_time h H,sub_eq_zero] at he
  exact ⟨h,H,he⟩

theorem edge_iff (hn : 2 ≤ n) (ha : a ∈ Icc 1 second.ell) :
    edge n a N ↔ N = endpoint n a := by
  obtain ⟨M,hM,he⟩ := error_zero hn ha.1
  have hm := edge_of_zero (by omega : 1 ≤ n) ha hM he
  have h (x : ℝ) : edge n a x ↔ x = M := by
    constructor
    · exact fun hx => (error_strict (by omega) (zero_le_one.trans ha.1)).injOn hx.1 hm.1
        ((edge_zero hx).trans he.symm)
    rintro rfl
    exact hm
  have h' : {x : ℝ | edge n a x} = {M} := by ext; exact h _
  rw [endpoint,h',csInf_singleton]
  exact h _

theorem first_edge (hn : 2 ≤ n) : edge n 1 (start n) :=
  (edge_iff hn ⟨le_rfl,ell_gt.le⟩).mpr rfl

theorem last_edge (hn : 2 ≤ n) : edge n second.ell (finish n) :=
  (edge_iff hn ⟨ell_gt.le,le_rfl⟩).mpr rfl

end Sumsets.Spectra.IntegerFamily.Intervals
