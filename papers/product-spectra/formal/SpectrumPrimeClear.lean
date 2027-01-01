module

public import SpectrumLargePrimes

/-! Clear one common denominator and pass back to rational polynomials. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Pencil
open Polynomial


local notation "Q" => algebraMap ℤ ℚ

theorem constant {c : ℚ} (hc : c ≠ 0) (P : ℚ[X]) : IsCoprime (C c) P := by
  refine ⟨C (c⁻¹),0,?_⟩
  rw [zero_mul,add_zero,← map_mul,inv_mul_cancel₀ hc,map_one]

theorem clear_both (U V : ℚ[X]) :
    ∃ a : ℚ, a ≠ 0 ∧ ∃ B D : ℤ[X], B.map Q = C a * U ∧ D.map Q = C a * V := by
  obtain ⟨b,hb,he⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) U
  obtain ⟨c,hc,hf⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) V
  rw [Algebra.smul_def,Polynomial.algebraMap_apply] at he hf
  have hb' : Q b ≠ 0 := by simpa using nonZeroDivisors.ne_zero hb
  have hc' : Q c ≠ 0 := by simpa using nonZeroDivisors.ne_zero hc
  refine ⟨Q b*Q c,mul_ne_zero hb' hc',C c*IsLocalization.integerNormalization (nonZeroDivisors ℤ) U,
    C b*IsLocalization.integerNormalization (nonZeroDivisors ℤ) V,?_,?_⟩
  · rw [Polynomial.map_mul,map_C,he,map_mul,mul_left_comm,mul_assoc]
  rw [Polynomial.map_mul,map_C,hf,map_mul,mul_assoc]

theorem prime_pencil {U V : ℚ[X]} (h : V.natDegree < U.natDegree) (hc : IsCoprime U V) :
    ∀ᶠ p : ℕ in atTop, p.Prime →
      Irreducible (C (p:ℚ)*U+V) ∧ (C (p:ℚ)*U+V).natDegree = U.natDegree := by
  obtain ⟨a,ha,B,D,hb,hd⟩ := clear_both U V
  have ht : D.natDegree < B.natDegree := by
    rw [← degree_map,← degree_map B,hd,hb,natDegree_C_mul ha,natDegree_C_mul ha]
    exact h
  have hq : IsCoprime (B.map Q) (D.map Q) := by
    rw [hb,hd]
    exact (constant ha _).mul_left ((constant ha _).symm.mul_right hc)
  filter_upwards [large_primes B D ht hq] with p ph hp
  have e := ph hp
  have eq : (C (p:ℤ)*B+D).map Q = (C (p:ℚ)*U+V)*C a := by
    rw [Polynomial.map_add,Polynomial.map_mul,map_C,hb,hd]
    rw [map_natCast]
    ring
  rw [eq,irreducible_mul_isUnit (isUnit_C.mpr (isUnit_iff_ne_zero.mpr ha))] at e
  have hg := natDegree_C_mul (p:=U) (show (p:ℚ) ≠ 0 by exact_mod_cast hp.ne_zero)
  exact ⟨e,(natDegree_add_eq_left_of_natDegree_lt (h.trans_eq hg.symm)).trans hg⟩

end Sumsets.Spectra.Pencil
