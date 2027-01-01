module

public import KumarQuestion
public import FourPrime
public import FourBad
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

/-!
# Three power sums in four variables

Question 4.15 of Neeraj Kumar, "Prime ideals and regular sequences of
power sum symmetric polynomials", arXiv:1309.1098v2.
-/

namespace PowerSum
open MvPolynomial

variable (K : Type) [Field K] [CharZero K] [IsAlgClosed K]

/-- The regular sequence criterion with the scale given by the gcd. -/
theorem regular_three (a b c : ℕ) (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    let d := Nat.gcd a (Nat.gcd b c)
    RingTheory.Sequence.IsRegular (R := MvPolynomial (Fin 4) K) (MvPolynomial (Fin 4) K) [ps a, ps b, ps c] ↔
      ¬(Odd (a / d) ∧ Odd (b / d) ∧ Odd (c / d)) ∧
      ¬∃ t : ℕ, 0 < t ∧ a = t ∧ b = 2*t ∧ c = 5*t := by
  intro d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ ha
  have hda : d ∣ a := Nat.gcd_dvd_left _ _
  have hdbc : d ∣ Nat.gcd b c := Nat.gcd_dvd_right _ _
  have hdb := hdbc.trans (Nat.gcd_dvd_left _ _)
  have hdc := hdbc.trans (Nat.gcd_dvd_right _ _)
  rw [← three_iff_regular]
  constructor
  · rintro ⟨ht, _⟩
    have exclude (t : ℕ) (htp : 0 < t) (hta : t ∣ a) (htb : t ∣ b) (htc : t ∣ c)
        (hb : (Odd (a / t) ∧ Odd (b / t) ∧ Odd (c / t)) ∨
          (a = t ∧ b = 2*t ∧ c = 5*t)) : False := by
      obtain ⟨u,v,ho,hu,hv,hw⟩ := ps_bad (K := K) a b c t ha hab hbc htp hta htb htc hb
      exact ho (three_in_span_pair _ _ _ u v ht hu hv hw)
    refine ⟨fun h => exclude d hd hda hdb hdc (.inl h), ?_⟩
    rintro ⟨t, htp, hat, hbt, hct⟩
    exact exclude t htp (hat ▸ dvd_refl a) (by rw [hbt]; simp) (by rw [hct]; simp)
      (.inr ⟨hat,hbt,hct⟩)
  · rintro ⟨h1,h2⟩
    have hg : Nat.gcd (a/d) (Nat.gcd (b/d) (c/d)) = 1 := by
      rw [Nat.gcd_div hdb hdc, Nat.gcd_div hda hdbc]
      exact Nat.div_self hd
    have haa : 0 < a/d := Nat.div_pos (Nat.le_of_dvd ha hda) hd
    have hab' := Nat.div_lt_div_of_lt_of_dvd hdb hab
    have hbc' := Nat.div_lt_div_of_lt_of_dvd hdc hbc
    have hn : ¬((Odd (a/d) ∧ Odd (b/d) ∧ Odd (c/d)) ∨
        (a/d = 1 ∧ b/d = 2 ∧ c/d = 5)) := by
      rintro (ho | ⟨h1', h2', h5'⟩)
      · exact h1 ho
      · apply h2
        refine ⟨d, hd, ?_, ?_, ?_⟩
        · simpa [h1'] using (Nat.div_mul_cancel hda).symm
        · simpa [h2'] using (Nat.div_mul_cancel hdb).symm
        · simpa [h5'] using (Nat.div_mul_cancel hdc).symm
    constructor
    · refine three_of_primes _ _ _ (ps_two a b ha hab) ?_
      intro J hJ hu hv hw
      apply prime_linear _ _ _ d haa hab' hbc' hd hg hn J hJ
      · rwa [Nat.mul_div_cancel' hda]
      · rwa [Nat.mul_div_cancel' hdb]
      · rwa [Nat.mul_div_cancel' hdc]
    · let f := eval (fun _ : Fin 4 => (0 : K))
      have hv (n : ℕ) (hn : 0 < n) : ps n ∈ RingHom.ker f := by
        simp [RingHom.mem_ker, f, ps, zero_pow hn.ne']
      have hh : (Ideal.span {ps a, ps b, ps c} : Ideal (MvPolynomial (Fin 4) K)) ≤
          RingHom.ker f := by
        apply Ideal.span_le.mpr
        intro r hr
        rcases hr with rfl | rfl | hr
        · exact hv a ha
        · exact hv b (ha.trans hab)
        · rw [Set.mem_singleton_iff] at hr
          rw [hr]
          exact hv c ((ha.trans hab).trans hbc)
      intro ho
      exact one_ne_zero ((map_one f).symm.trans (RingHom.mem_ker.mp (hh ho)))

/-- Kumar, Question 4.15, over the complex numbers. The expressions in the
list are the sums of the indicated powers of the four variables. -/
theorem kumar (a b c : ℕ) (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    let g := Nat.gcd a (Nat.gcd b c)
    RingTheory.Sequence.IsRegular (R := MvPolynomial (Fin 4) ℂ) (MvPolynomial (Fin 4) ℂ)
      [∑ i : Fin 4, X i ^ a, ∑ i : Fin 4, X i ^ b, ∑ i : Fin 4, X i ^ c] ↔
      ¬(Odd (a / g) ∧ Odd (b / g) ∧ Odd (c / g)) ∧
      ¬∃ d : ℕ, 0 < d ∧ a = d ∧ b = 2*d ∧ c = 5*d :=
  regular_three ℂ a b c ha hab hbc

/-- Answer the standalone statement using Mathlib's regular sequences. -/
theorem answer_kumar : KumarQuestion := by
  intro a b c ha hab hbc
  simpa only [Nat.gcd_assoc, Prod.mk.injEq, Nat.pos_iff_ne_zero,
    Nat.one_le_iff_ne_zero] using kumar a b c ha hab hbc

end PowerSum
