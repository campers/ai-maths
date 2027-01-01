module

public import SpectrumBinaryCoefficients

/-! The value at the test point has strictly smaller norm than the constant term. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Binary
open Polynomial

variable {x y z t u v : A} {r s : ℝ} {k n m : ℕ}


variable {c : ℚ}

theorem Good.rest (g : Good c) (h : ‖z‖ < 1) (hr : 0 < r) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖4*(c:A)*y^2 - 2*(z-3+2*c)*x*y‖ < r^2 := by
  apply sub_lt
  · rw [norm_mul,g.constant,norm_pow]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy 2) (by norm_num)).trans_lt
      (mul_lt_of_lt_one_left (by positivity) (by norm_num))
  rw [norm_mul,norm_mul,norm_mul,two,mul_assoc,mul_assoc (1/2:ℝ)]
  calc
    _ ≤ (1/2:ℝ)*(1*(r*r)) := by
      have hb := (g.middle h).le
      gcongr
    _ < r^2 := by nlinarith

theorem value' (z : A) (c : ℚ) (n : ℕ) :
    aeval z (P c n) = (15-z)*left z n^2 +
      (4*c*right z n^2 - 2*(z-3+2*c)*left z n*right z n) := by rw [value]; ring

theorem Good.origin (g : Good c) (m : ℕ) :
    ‖aeval (0:A) (P c (2*m))‖ = ((1/2:ℝ)^m)^2 := by
  obtain ⟨hl,hr⟩ := Binary.origin m
  have he : ‖((15:A)-0)*left 0 (2*m)^2‖ = ((1/2:ℝ)^m)^2 := by
    rw [norm_mul,fifteen (by simp),norm_pow,hl,one_mul]
  rw [value',ultra.add_eq_left_of_lt norm_neg (by
    rw [he]
    exact g.rest (by simp) (by positivity) hl.le hr),he]

theorem Good.drop (g : Good c) (k : ℕ) :
    ∃ z : A, Radius z (2^k) ∧
      ‖aeval z (P c (2*2^k))‖ < ‖aeval (0:A) (P c (2*2^k))‖ := by
  have hk : 0 < (2:ℕ)^k := by positivity
  obtain ⟨z,he⟩ := IsAlgClosed.exists_pow_nat_eq ((14:A)^(2^k))
    (show 0 < 2*2^k-1 by omega)
  have h : Radius z (2^k) := ⟨hk,by rw [← norm_pow,he,norm_pow,fourteen]⟩
  have hl := h.left_lt he
  refine ⟨z,h,?_⟩
  rw [g.origin,value']
  apply add_lt _ (g.rest h.lt (by positivity) hl.le h.right_eq.le)
  rw [norm_mul,fifteen h.lt,one_mul,norm_pow]
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (by positivity) (by decide : 2 ≠ 0)).2 hl

end Sumsets.Spectra.IntegerFamily.Binary
