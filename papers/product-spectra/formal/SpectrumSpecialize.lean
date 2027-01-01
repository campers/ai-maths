module

public import SpectrumPlaneClear
public import SpectrumPolynomialDegree

/-! The two integral specialisations differ from (25) only by explicit scalar factors. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Distribution
open Polynomial

theorem full_spec (m : ℕ) {t : ℤ} {c : ℚ} (ht : (t:ℚ)*c=36) :
    specialize (family false m) t = C (t:ℚ)*equation 587 1276 0 c m := by
  have hg : grow 587 1276 (X : ℚ[X]) m = column 587 1276 m := by
    simpa only [map_ofNat] using grow_Q 587 1276 m
  rw [spec,pol,ite_eq_right (by decide),hg,line_clear (c:=C c) (by rw [← map_mul,ht,map_ofNat])]
  simp only [equation,G,J,map_ofNat,map_zero,map_neg,map_add,map_mul,add_zero]

theorem side_spec (m : ℕ) {t : ℤ} {c : ℚ} (ht : (t:ℚ)*c=36) :
    specialize (family true m) t =
      C ((11*(t:ℚ))^2)*equation 1 8 (shift c m) c m := by
  have hg : grow 1 8 (X : ℚ[X]) m = column 1 8 m := by
    simpa only [map_ofNat,map_one] using grow_Q 1 8 m
  have he : (11:ℚ)*t*shift c m=36*offset m := by
    unfold shift offset
    linear_combination (4*16^m*7452)*ht
  have hc := congrArg (C : ℚ →+* ℚ[X]) he
  simp only [map_mul,map_ofNat] at hc
  rw [spec,pol,ite_eq_left rfl,hg,off,conic_clear (c:=C c) (e:=C (shift c m))
    (by rw [← map_mul,ht,map_ofNat]) hc]
  simp only [equation,G,J,map_ofNat,map_neg,map_add,map_mul,map_pow]

theorem branch_spec {m : ℕ} {t : ℤ} {a b r c : ℚ} (ht : (t:ℚ)*c=36)
    (hb : branches a b r c m) :
    ∃ (i : Bool) (u : ℚ), u ≠ 0 ∧ specialize (family i m) t = C u*equation a b r c m := by
  have hn : (t:ℚ) ≠ 0 := by intro h; rw [h,zero_mul] at ht; norm_num at ht
  rcases hb with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact ⟨false,t,hn,full_spec _ ht⟩
  exact ⟨true,_,pow_ne_zero _ (mul_ne_zero (by norm_num) hn),side_spec _ ht⟩

theorem specialize_degree {m : ℕ} (hm : 1 ≤ m) (i : Bool) :
    (specialize (family i m) 66816).natDegree = 2*m := by
  have ht : ((66816:ℤ):ℚ)*(1/1856) = 36 := by norm_num
  have hc : (1/1856:ℚ) ∈ Ioc (0:ℚ) (1/1856) := by constructor <;> norm_num
  cases i
  · rw [full_spec m ht,natDegree_C_mul (by norm_num)]
    exact degree_eq hm hc (.inl ⟨rfl,rfl,rfl⟩)
  rw [side_spec m ht,natDegree_C_mul (by norm_num)]
  exact degree_eq hm hc (.inr ⟨rfl,rfl,rfl⟩)

theorem deg_pos {m : ℕ} (hm : 1 ≤ m) (i : Bool) : 0 < deg (family i m) := by
  have h : (specialize (family i m) 66816).natDegree ≤ deg (family i m) := natDegree_map_le
  rw [specialize_degree hm i] at h
  omega

end Sumsets.Spectra.IntegerFamily.Distribution
