module

public import SpectrumBinaryForm

/-! Both polynomials admit a root on the circle at every index 2^k with k ≥ 1. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Binary
open Polynomial IntermediateField

variable {x y z a b c t u v : A} {n m k : ℕ} {p q r d : ℚ}

theorem origin' (hb : branches p q r d (2*m)) (hm : 0 < m) (hd : ‖4*(d:A)‖ ≤ 1) :
    ‖aeval (0:A) (equation p q r d (2*m))‖ = ((1/2:ℝ)^m)^2 := by
  obtain ⟨hx,hy⟩ := (initial hb).origin (shift_bound hb hm hd)
  rw [evaluate]
  exact value_origin hd hx hy

theorem test_point (hb : branches p q r d (2*2^k)) (hd : ‖4*(d:A)‖ ≤ 1) :
    ∃ z : A, Radius z (2^k) ∧
      ‖aeval z (equation p q r d (2*2^k))‖ < ‖aeval (0:A) (equation p q r d (2*2^k))‖ := by
  have hk : 0 < (2:ℕ)^k := by positivity
  obtain ⟨u,hu,he⟩ := reduce_test hd
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (u*(14:A)^(2^k)) (show 0 < 2*2^k-1 by omega)
  have hh : ‖(14:A)^(2^k)‖ = (1/2:ℝ)^(2^k) := by rw [norm_pow,fourteen]
  have h : Radius z (2^k) := ⟨hk,by rw [← norm_pow,hz,norm_mul,hu,one_mul,hh]⟩
  have hi := initial hb
  refine ⟨z,h,?_⟩
  rw [origin' hb hk hd,evaluate]
  apply small_scaled h.lt hd he hh (by positivity)
  · apply reduce_div hh (by positivity) (sub_le hu.le norm_one.le)
    rw [sub_mul,one_mul,← hz]
    exact h.column hi (shift_bound hb hk hd)
  apply reduce_div hh (by positivity) hu.le
  have hg := h.row hi
  rw [Close,norm_pow,h.eq,hz] at hg
  exact hg

theorem both_roots (hb : branches p q r d (2*2^k)) (hd : ‖4*(d:A)‖ ≤ 1) :
    ∃ z : A, Radius z (2^k) ∧ aeval z (equation p q r d (2*2^k)) = 0 ∧
      IsIntegral ℚ z ∧ R p q z (2*2^k) ≠ 0 := by
  obtain ⟨x,hx,h⟩ := test_point hb hd
  obtain ⟨z,hz,he⟩ := circle _ h
  have hr : Radius z (2^k) := ⟨hx.size,hz ▸ hx.eq⟩
  have hn : equation p q r d (2*2^k) ≠ 0 := by intro e;rw [e,map_zero,map_zero] at h;exact lt_irrefl _ h
  refine ⟨z,hr,he,IsAlgebraic.isIntegral (K:=ℚ) ⟨_,hn,he⟩,norm_pos_iff.mp ?_⟩
  rw [(hr.row (initial hb)).eq,norm_pow,hr.eq]
  positivity

end Sumsets.Spectra.IntegerFamily.Binary
