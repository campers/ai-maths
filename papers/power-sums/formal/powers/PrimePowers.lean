module

public import CSSQuestion
public import PrimeBad
public import PrimeNormal
public import PrimeNonNormal

@[expose] public section

/-!
# Primality and normality of quadric pairs

The domain and integral-closure classifications are proved separately.
The final theorem answers the question in CSSQuestion using both.
-/

namespace PowerSum
open MvPolynomial
local notation "R" => MvPolynomial (Fin 4) ℂ
local notation:max "I" n:max => (Ideal.span {ps 2,ps n} : Ideal R)

private lemma allowed {n : ℕ} (h : n % 4 ≠ 2) : Odd n ∨ 4 ∣ n := by
  by_cases h4 : 4 ∣ n
  · exact .inr h4
  exact .inl ⟨n / 2, by omega⟩

/-- The exact prime criterion, including all exceptional degrees. -/
theorem quadric_prime_iff (n : ℕ) (hn : 2 < n) :
    (I n).IsPrime ↔ n ≠ 5 ∧ n ≠ 8 ∧ n % 4 ≠ 2 := by
  constructor
  · intro hp
    by_contra h
    exact quadric_bad n hn (by tauto) hp
  rintro ⟨h5,h8,h2⟩
  rcases allowed h2 with h|h
  · exact quadric_odd n hn h h5
  · exact quadric_four n hn h h8

/-- The full normal domain criterion at first degree two. -/
theorem quadric_normal_iff (n : ℕ) (hn : 2 < n) :
    (IsDomain (R ⧸ I n) ∧ IsIntegrallyClosed (R ⧸ I n)) ↔
      n % 4 ≠ 2 ∧ n % 3 ≠ 2 := by
  rw [Ideal.Quotient.isDomain_iff_prime]
  constructor
  · rintro ⟨hp,hc⟩
    refine ⟨((quadric_prime_iff n hn).mp hp).2.2,?_⟩
    intro h3
    exact quadric_non_normal n hn (by omega) hc
  rintro ⟨h4,h3⟩
  have hp := (quadric_prime_iff n hn).mpr (by omega)
  exact ⟨hp,quadric_normal n hn (allowed h4) (by omega)⟩

/-- The progression left open in Kumar, arXiv:1309.1098v2, Remark 4.10. -/
theorem kumar_prime (k : ℕ) (hk : 1 ≤ k) :
    (Ideal.span {ps 2,ps (6*k+5)} : Ideal R).IsPrime :=
  quadric_odd _ (by omega) ⟨3*k+2, by omega⟩ (by omega)

/-- Conca, Singh and Soundararajan, Remark 3.3(4), over the complex numbers. -/
theorem answer_css : CSSQuestion := by
  intro n hn A
  change (IsDomain (R ⧸ I n) ∧ ¬ IsIntegrallyClosed (R ⧸ I n)) ↔ _
  have hd : IsDomain (R ⧸ I n) ↔ n ≠ 5 ∧ n ≠ 8 ∧ n % 4 ≠ 2 :=
    by rw [Ideal.Quotient.isDomain_iff_prime, quadric_prime_iff n hn]
  constructor
  · rintro ⟨hp,hc⟩
    obtain ⟨h5,h8,h4⟩ := hd.mp hp
    have h3 : n % 3 = 2 := by
      by_contra he
      exact hc ((quadric_normal_iff n hn).mpr ⟨h4,he⟩).2
    by_cases he : n % 2 = 1
    · exact ⟨n/6, by omega, .inl (by omega)⟩
    · exact ⟨n/12, by omega, .inr (by omega)⟩
  rintro ⟨k,hk,he⟩
  have hp := hd.mpr (by omega)
  exact ⟨hp, fun hc => ((quadric_normal_iff n hn).mp ⟨hp,hc⟩).2 (by omega)⟩

end PowerSum
