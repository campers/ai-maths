module

public import SpectrumSpecialize

/-! The sign at seven contradicts the leading coefficient of any possible constant difference of the square roots. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Distribution
open Polynomial Sumsets.Spectra.AllDegrees

theorem no_constant {a b : ℚ} {m : ℕ} {F P : ℚ[X]}
    (hm : 1 ≤ m) (hf : Top F m a) (hp : Top P m b)
    (ha : 0 < a) (hb : b < 0) (hf₇ : F.eval 7 < 0) (hp₇ : P.eval 7 = 0)
    (Y : ℚ[X]) (he : Y^2 = F^2+P) : (Y-F).natDegree ≠ 0 := by
  intro hz
  let k := (Y-F).coeff 0
  have hh : Y-F = C k := eq_C_of_natDegree_eq_zero hz
  have hd : P = C (2*k)*F+C (k^2) := by
    rw [sub_eq_iff_eq_add.mp hh,add_comm (C k)] at he
    rw [map_mul,map_ofNat,map_pow]
    linear_combination -he
  have hb' := hp.at_m
  rw [hd,coeff_add,coeff_C_mul,hf.at_m,(const_top (k^2) hm).at_m] at hb'
  have hk : k < 0 := by
    by_contra! hn
    nlinarith only [hb,hb',mul_nonneg hn ha.le]
  rw [hd,eval_add,eval_mul,eval_C,eval_C] at hp₇
  nlinarith only [mul_pos_of_neg_of_neg hk hf₇,sq_nonneg k,hp₇]

theorem no_square {a b : ℚ} {m : ℕ} {F P : ℚ[X]}
    (hm : 1 ≤ m) (hf : Top F m a) (hp : Top P m b)
    (ha : 0 < a) (hb : b < 0) (hf₇ : F.eval 7 < 0) (hp₇ : P.eval 7 = 0)
    (Y : ℚ[X]) : Y^2 ≠ F^2+P := by
  intro he
  have h₁ := no_constant hm hf hp ha hb hf₇ hp₇ Y he
  have h₂ := no_constant hm hf hp ha hb hf₇ hp₇ (-Y) (by rw [neg_sq,he])
  rw [show -Y-F = -(Y+F) by ring,natDegree_neg] at h₂
  have h₃ : P = (Y+F)*(Y-F) := by linear_combination -he
  have h₄ := hp.exact_degree hb.ne
  rw [h₃,natDegree_mul (ne_zero_of_natDegree_gt (Nat.pos_of_ne_zero h₂))
    (ne_zero_of_natDegree_gt (Nat.pos_of_ne_zero h₁))] at h₄
  have hl := natDegree_sub_le (Y+F) (Y-F)
  rw [show Y+F-(Y-F)=C 2*F by rw [map_ofNat]; ring,
    natDegree_C_mul (by norm_num),hf.exact_degree ha.ne'] at hl
  omega

theorem cancel_square {D B : ℚ[X]} (hb : B ≠ 0)
    (hd : ∀ p : ℚ[X], p^2 ≠ D) (y : ℚ[X]) : y^2 ≠ B^2*D := by
  intro h
  have hs : B^2 ∣ y^2 := ⟨D,h⟩
  obtain ⟨p,rfl⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hs
  rw [mul_pow] at h
  exact hd p (mul_left_cancel₀ (pow_ne_zero _ hb) h)

end Sumsets.Spectra.IntegerFamily.Distribution
