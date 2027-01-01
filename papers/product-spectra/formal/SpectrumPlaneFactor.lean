module

public import SpectrumPlaneParameter

/-! Primitive linear and quadratic polynomials over a domain. A proper split of the quadratic forces a square discriminant. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.IntegerFamily.Distribution
open Polynomial

variable {R : Type*} [CommRing R] [IsDomain R]

theorem reduce_factor {p : R[X]} (hp : p.IsPrimitive) (hn : 0 < p.natDegree)
    (hr : ∀ u v : R[X], p = u*v → 0 < u.natDegree → 0 < v.natDegree →
      p.natDegree = u.natDegree+v.natDegree → False) : Irreducible p := by
  refine ⟨not_isUnit_of_natDegree_pos _ hn,?_⟩
  intro u v he
  have ih := isPrimitive_iff_isUnit_of_C_dvd.mp hp
  by_cases hu : u.natDegree = 0
  · left
    have hd : u ∣ p := ⟨v,he⟩
    rw [eq_C_of_natDegree_eq_zero hu] at hd ⊢
    exact isUnit_C.mpr (ih _ hd)
  by_cases hv : v.natDegree = 0
  · right
    have hd : v ∣ p := ⟨u,he.trans (mul_comm u v)⟩
    rw [eq_C_of_natDegree_eq_zero hv] at hd ⊢
    exact isUnit_C.mpr (ih _ hd)
  have gu := Nat.pos_of_ne_zero hu
  have gv := Nat.pos_of_ne_zero hv
  exact (hr u v he gu gv (he ▸ natDegree_mul (ne_zero_of_natDegree_gt gu)
    (ne_zero_of_natDegree_gt gv))).elim

theorem param_linear {a b : R} (ha : a ≠ 0) (hp : (C a*X+C b).IsPrimitive) :
    Irreducible (C a*X+C b) := by
  have hd : (C a*X+C b).natDegree = 1 := by
    rw [natDegree_add_eq_left_of_natDegree_lt,natDegree_C_mul_X _ ha]
    rw [natDegree_C,natDegree_C_mul_X _ ha]
    decide
  exact reduce_factor hp (by omega) (by intros; omega)

omit [IsDomain R] in
theorem split_linear {u v : R[X]} {a b c : R}
    (he : C a*X^2+C b*X+C c = u*v) (hu : u.natDegree ≤ 1) (hv : v.natDegree ≤ 1) :
    ∃ y : R, y^2 = b^2-4*a*c := by
  obtain ⟨x,y,rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one hu
  obtain ⟨z,w,rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one hv
  have he' : C a*X^2+C b*X+C c = C (x*z)*X^2+C (x*w+y*z)*X+C (y*w) := by
    rw [he,map_mul,map_add,map_mul,map_mul,map_mul]
    ring
  have h₀ := congrArg (fun p : R[X] => p.coeff 0) he'
  have h₁ := congrArg (fun p : R[X] => p.coeff 1) he'
  have h₂ := congrArg (fun p : R[X] => p.coeff 2) he'
  simp +decide only [coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C,↓reduceIte,
    zero_add,add_zero] at h₀ h₁ h₂
  refine ⟨x*w-y*z,?_⟩
  rw [h₀,h₁,h₂]
  ring

theorem param_quadratic {a b c : R} (ha : a ≠ 0) (hp : (C a*X^2+C b*X+C c).IsPrimitive)
    (hs : ∀ y : R, y^2 ≠ b^2-4*a*c) : Irreducible (C a*X^2+C b*X+C c) := by
  have hd : (C a*X^2+C b*X+C c).natDegree = 2 := by
    have hl : (C b*X).natDegree ≤ 1 := by
      simpa using natDegree_C_mul_le b (X : R[X])
    rw [add_assoc,natDegree_add_eq_left_of_natDegree_lt,natDegree_C_mul_X_pow _ _ ha]
    rw [natDegree_C_mul_X_pow _ _ ha]
    exact (natDegree_add_le _ _).trans_lt (max_lt (by omega) (by rw [natDegree_C]; decide))
  apply reduce_factor hp (by omega)
  intro u v he hu hv hd'
  obtain ⟨y,hy⟩ := split_linear he (by omega) (by omega)
  exact hs y hy

end Sumsets.Spectra.IntegerFamily.Distribution
