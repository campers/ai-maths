module

public import SpectrumConvolution

/-! Bound integer factors by their height and degree, with no need to split the polynomial into roots. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Pencil
open Polynomial


@[expose] def box (n : ℕ) (C : ℝ) :=
  {p : ℤ[X] | p.natDegree ≤ n ∧ ∀ i, |(p.coeff i:ℝ)| ≤ C}

theorem box_finite (n : ℕ) (r : ℝ) : (box n r).Finite := by
  obtain ⟨m,hm⟩ := exists_int_gt r
  let f : ℤ[X] → Fin (n+1) → ℤ := fun p i => p.coeff i.val
  have hi : InjOn f (box n r) := by
    intro p hp q hq h
    ext i
    by_cases he : i ≤ n
    · exact congrFun h (⟨i,by omega⟩ : Fin (n+1))
    rw [coeff_eq_zero_of_natDegree_lt (hp.1.trans_lt (not_le.mp he)),
        coeff_eq_zero_of_natDegree_lt (hq.1.trans_lt (not_le.mp he))]
  apply Set.Finite.of_finite_image _ hi
  have hs : {g : Fin (n+1) → ℤ | ∀ i, g i ∈ Icc (-m) m}.Finite :=
    Set.Finite.pi' fun _ => finite_Icc _ _
  apply hs.subset
  rintro _ ⟨p,hp,rfl⟩ i
  have he := (hp.2 i.val).trans hm.le
  change p.coeff i.val ∈ _
  exact abs_le.mp (by exact_mod_cast he : |p.coeff i.val| ≤ m)

@[expose] def scaled (p : ℤ[X]) (r : ℝ) (k : ℕ) := (p.coeff k:ℝ)/r

theorem scale {p : ℤ[X]} {n : ℕ} (hp : p ≠ 0) (hd : p.natDegree ≤ n) :
    ∃ r : ℝ, 0 < r ∧ (∀ i, |(p.coeff i:ℝ)| ≤ r) ∧ normal n (scaled p r) := by
  obtain ⟨i,hi,hm⟩ := Finset.exists_max_image (Finset.range (n+1))
    (fun i => |(p.coeff i:ℝ)|) ⟨0,by simp⟩
  have hl := hm p.natDegree (Finset.mem_range.mpr (by omega))
  have he : (p.coeff p.natDegree:ℝ) ≠ 0 := by
    exact_mod_cast (show p.coeff p.natDegree ≠ 0 from leadingCoeff_ne_zero.mpr hp)
  have hh := (abs_pos.mpr he).trans_le hl
  have hu (j : ℕ) : |(p.coeff j:ℝ)| ≤ |(p.coeff i:ℝ)| := by
    by_cases hj : j ≤ n
    · exact hm _ (Finset.mem_range.mpr (by omega))
    rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt (not_le.mp hj))]
    simp
  refine ⟨_,hh,hu,?_,⟨i,Nat.le_of_lt_succ (Finset.mem_range.mp hi),?_⟩⟩
  · intro j
    rw [scaled,abs_div,abs_abs]
    exact (div_le_one hh).mpr (hu _)
  rw [scaled,abs_div,abs_abs,div_self hh.ne']

theorem product_scale (p q : ℤ[X]) (x y : ℝ) (k : ℕ) :
    conv (scaled p x) (scaled q y) k = ((p*q).coeff k:ℝ)/(x*y) := by
  unfold conv scaled
  rw [coeff_mul]
  push_cast
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => div_mul_div_comm _ _ _ _

theorem prime_le {p : ℕ} {m : ℤ} (hd : (p:ℤ) ∣ m) (hm : m ≠ 0) :
    (p:ℝ) ≤ |(m:ℝ)| := by
  have h : (p:ℤ) ≤ |m| := Int.le_of_dvd (abs_pos.mpr hm) (by simpa using hd)
  exact_mod_cast h

end Sumsets.Spectra.Pencil
