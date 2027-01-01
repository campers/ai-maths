module

public import SpectrumRationalHeight

/-! A height bound for the roots of any one rational polynomial by Horner evaluation. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.AllRoots
open Polynomial Height

theorem horner (n : ℕ) (p : ℚ[X]) (hn : p.natDegree ≤ n) :
    ∃ B : ℝ, ∀ (K : Type) [Field K] [NumberField K] (z : K),
      logHeight₁ (aeval z p) ≤ B*wt K+n*logHeight₁ z := by
  induction n generalizing p with
  | zero =>
    obtain ⟨a,rfl⟩ := natDegree_eq_zero.mp (by omega : p.natDegree = 0)
    refine ⟨logHeight₁ a,?_⟩
    intro K _ _ z
    simp [cast_log]
  | succ n ih =>
    have h : p.divX.natDegree ≤ n := by
      rw [natDegree_divX_eq_natDegree_tsub_one]
      omega
    obtain ⟨B,hB⟩ := ih p.divX h
    refine ⟨1+B+logHeight₁ (p.coeff 0),?_⟩
    intro K _ _ z
    have he := addH (aeval z p.divX*z) ((p.coeff 0):K)
    have he' : aeval z p.divX*z + ((p.coeff 0):K) = aeval z p := by
      simpa using congrArg (aeval z) p.divX_mul_X_add
    rw [he',cast_log] at he
    push_cast
    linarith only [he,hB K z,logHeight₁_mul_le (aeval z p.divX) z]

/-- The bound can depend on the polynomial but not the containing field. -/
theorem fixed_poly (p : ℚ[X]) (hp : 0 < p.natDegree) :
    ∃ B : ℝ, ∀ (K : Type) [Field K] [NumberField K] (z : K),
      aeval z p = 0 → logHeight₁ z ≤ B*wt K := by
  obtain ⟨B,hB⟩ := horner _ _ p.eraseLead_natDegree_le
  refine ⟨B+logHeight₁ p.leadingCoeff,?_⟩
  intro K _ _ z hz
  have hc : (p.leadingCoeff:K) ≠ 0 := by
    exact_mod_cast leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hp)
  have ht : aeval z p.eraseLead + (p.leadingCoeff:K)*z^p.natDegree = 0 := by
    have hm : (algebraMap ℚ K) p.leadingCoeff = (p.leadingCoeff:K) := by simp
    simpa only [map_add,map_mul,map_pow,aeval_X,aeval_C,hm,hz]
      using congrArg (aeval z) p.eraseLead_add_C_mul_X_pow
  have he : z^p.natDegree = -aeval z p.eraseLead / (p.leadingCoeff:K) := by
    rw [eq_div_iff hc,mul_comm]
    exact eq_neg_of_add_eq_zero_right ht
  have hv := divH (-aeval z p.eraseLead) (p.leadingCoeff:K)
  rw [← he,logHeight₁_pow,logHeight₁_neg,cast_log] at hv
  have hd := hB K z
  rw [Nat.cast_sub hp,Nat.cast_one] at hd
  linarith only [hd,hv]

end Sumsets.Spectra.IntegerFamily.AllRoots
