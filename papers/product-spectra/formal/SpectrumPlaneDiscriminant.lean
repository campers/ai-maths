module

public import SpectrumPlaneSquare
public import SpectrumPlaneColumns

/-! The two pieces of the reduced discriminant have degree m and opposite signs at the top. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Distribution
open Polynomial Sumsets.Spectra.AllDegrees

@[expose] def center (m : ℕ) : ℚ[X] :=
  2*11*(J 1 8 m-G 1 8 m)-C (offset m)*(X-3)

@[expose] def remainder (m : ℕ) : ℚ[X] :=
  C (12*11*offset m)*((7-X)*G 1 8 m)

theorem discriminant (m : ℕ) :
    (36*11*coeff₁ X (G 1 8 m) (J 1 8 m) (offset m))^2 -
      4*(11^2*coeff₀ X (G 1 8 m) (J 1 8 m))*(36^2*coeff₂ X (J 1 8 m) (offset m)) =
    (72*11*J 1 8 m)^2*(center m^2+remainder m) := by
  rw [off]
  unfold coeff₀ coeff₁ coeff₂ center remainder
  rw [map_mul,map_mul,map_ofNat,map_ofNat]
  ring

theorem leading {k : ℕ} (hk : 1 ≤ k) :
    Top (center (k+1)) (k+1) 198 ∧
    Top (remainder (k+1)) (k+1) (-1188*offset (k+1)) := by
  obtain ⟨hj,hg⟩ := column_top 1 8 k
  rw [ite_eq_right (Nat.ne_of_gt hk)] at hg
  have hx : Top (X : ℚ[X]) (k+1) 0 := by
    have hd : (X : ℚ[X]).natDegree < k+1 := by rw [natDegree_X]; omega
    exact ⟨hd.le,coeff_eq_zero_of_natDegree_lt hd⟩
  have hu := ((hj.sub hg.up).scale (2*11)).sub
    ((hx.sub (const_top 3 (by omega))).scale (offset (k+1)))
  have hv := (((hg.scale 7).up.sub hg.step).scale (12*11*offset (k+1)))
  constructor
  · simpa [center,map_ofNat,show (2*11*(1+8):ℚ)=198 by norm_num] using hu
  unfold remainder
  rw [sub_mul]
  convert hv using 1
  · rw [map_ofNat]
  ring

theorem center_sign {m : ℕ} (hm : 1 ≤ m) : (center m).eval 7 < 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  have h := map_grow (evalRingHom (7:ℚ)) (C 1) (C 8) X (k+1)
  simp only [grow_Q,coe_evalRingHom,eval_C,eval_X,seven_formula] at h
  simp only [center,J,G,eval_sub,eval_mul,eval_C,eval_X,eval_ofNat,h.1,h.2,offset,pow_succ]
  have hp : 0 < (7:ℚ)^k := by positivity
  have hq := pow_le_pow_left₀ (by norm_num : (0:ℚ) ≤ 7) (by norm_num : (7:ℚ) ≤ 16) k
  linarith only [hp,hq]

theorem reduced_nonsquare {m : ℕ} (hm : 2 ≤ m) (Y : ℚ[X]) :
    Y^2 ≠ center m^2+remainder m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  obtain ⟨h,g⟩ := leading (k:=k) (by omega)
  apply no_square (by omega) h g (by norm_num) _ (center_sign (by omega)) _ Y
  · have hu : 0 < (offset (k+1) : ℚ) := by unfold offset; positivity
    linarith only [hu]
  simp [remainder]

end Sumsets.Spectra.IntegerFamily.Distribution
