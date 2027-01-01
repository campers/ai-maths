module

public import Mathlib.RingTheory.Polynomial.GaussLemma
public import SpectrumPrimeBox

/-! A reducible member of a pencil has a factor whose leading coefficient is a multiple of the prime. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Pencil
open Polynomial


/-- If the image is reducible over the rationals, there are integer factors
of strictly positive degree, even when the polynomial has content. -/
theorem factors (P : ℤ[X]) (h : 0 < P.natDegree)
    (hr : ¬ Irreducible (P.map (algebraMap ℤ ℚ))) :
    ∃ A B : ℤ[X], P = A*B ∧ 0 < A.natDegree ∧ 0 < B.natDegree := by
  have hp : P ≠ 0 := ne_zero_of_natDegree_gt h
  have hc : P.content ≠ 0 := mt content_eq_zero_iff.mp hp
  have hu : IsUnit (C (algebraMap ℤ ℚ P.content)) :=
    isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by simpa using hc))
  have hm : ¬ Irreducible P.primPart := by
    intro e
    apply hr
    rw [P.eq_C_content_mul_primPart,Polynomial.map_mul,map_C,mul_comm,irreducible_mul_isUnit hu]
    exact P.isPrimitive_primPart.irreducible_iff_irreducible_map_fraction_map.mp e
  have hn : ¬ IsUnit P.primPart := by
    intro hu'
    exact h.ne' (P.natDegree_primPart.symm.trans (natDegree_eq_zero_of_isUnit hu'))
  rw [irreducible_iff,not_and] at hm
  have ex := hm hn
  push Not at ex
  obtain ⟨a,b,he,ha,hb⟩ := ex
  have pos (p : ℤ[X]) (hd : p ∣ P.primPart) (he : ¬ IsUnit p) : 0 < p.natDegree := by
    by_contra! h₀
    have ec := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h₀)
    apply he
    rw [ec] at hd ⊢
    exact isUnit_C.mpr (P.isPrimitive_primPart _ hd)
  refine ⟨C P.content*a,b,?_,?_,?_⟩
  · rw [mul_assoc,← he,← P.eq_C_content_mul_primPart]
  · rw [natDegree_C_mul hc]
    exact pos _ ⟨b,he⟩ ha
  exact pos _ (by rw [he];exact dvd_mul_left _ _) hb

@[expose] def atPrime (U V : ℤ[X]) (p : ℕ) := C (p:ℤ)*U+V

theorem degree_atPrime {U V : ℤ[X]} (h : V.natDegree < U.natDegree)
    {p : ℕ} (hp : p.Prime) :
    (atPrime U V p).natDegree = U.natDegree ∧
    (p:ℤ) ∣ (atPrime U V p).leadingCoeff := by
  have he := natDegree_C_mul (p:=U) (show (p:ℤ) ≠ 0 by exact_mod_cast hp.ne_zero)
  have hl := h.trans_eq he.symm
  unfold atPrime
  refine ⟨(natDegree_add_eq_left_of_natDegree_lt hl).trans he,?_⟩
  rw [add_comm,leadingCoeff_add_of_degree_lt (degree_lt_degree hl),
    leadingCoeff_mul,leadingCoeff_C]
  exact dvd_mul_right _ _

theorem large_factor {U V : ℤ[X]} (h : V.natDegree < U.natDegree)
    {p : ℕ} (hp : p.Prime)
    (hr : ¬ Irreducible ((atPrime U V p).map (algebraMap ℤ ℚ))) :
    ∃ A B : ℤ[X], atPrime U V p = A*B ∧ 0 < A.natDegree ∧ 0 < B.natDegree ∧
      (p:ℤ) ∣ B.leadingCoeff := by
  obtain ⟨he,hl⟩ := degree_atPrime h hp
  obtain ⟨a,b,ha,ha',hb'⟩ := factors _ ((Nat.zero_le _).trans_lt (h.trans_eq he.symm)) hr
  rw [ha,leadingCoeff_mul] at hl
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hl with hd|hd
  · exact ⟨b,a,ha.trans (mul_comm _ _),hb',ha',hd⟩
  exact ⟨a,b,ha,ha',hb',hd⟩

end Sumsets.Spectra.Pencil
