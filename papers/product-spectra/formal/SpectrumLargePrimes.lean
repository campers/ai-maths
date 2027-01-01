module

public import SpectrumPencilQuestion
public import SpectrumPrimeFactors

/-! Cavachi's theorem over the rationals (J. Number Theory 82, 2000, 96–99).
Coprimality prevents any nonconstant factor from dividing two different members of the pencil. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Pencil
open Polynomial


variable {U V : ℤ[X]}
local notation "Q" => algebraMap ℤ ℚ

theorem degree_map (a : ℤ[X]) : (a.map Q).natDegree = a.natDegree :=
  natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ) _

theorem one_prime (hc : IsCoprime (U.map Q) (V.map Q))
    {A : ℤ[X]} (ha : 0 < A.natDegree) :
    {p : ℕ | A ∣ atPrime U V p}.Subsingleton := by
  intro p hp q hq
  by_contra h
  have h₁ := Polynomial.map_dvd Q (show A ∣ atPrime U V p from hp)
  have h₂ := Polynomial.map_dvd Q (show A ∣ atPrime U V q from hq)
  have hu : A.map Q ∣ U.map Q := by
    have he : Q (p:ℤ) - Q (q:ℤ) ≠ 0 := sub_ne_zero.mpr (by simpa using h)
    apply (isUnit_C.mpr (isUnit_iff_ne_zero.mpr he)).dvd_mul_left.mp
    rw [map_sub,sub_mul]
    simpa [atPrime,Polynomial.map_add,Polynomial.map_mul,map_C] using dvd_sub h₁ h₂
  have hv : A.map Q ∣ V.map Q := by
    rw [atPrime,Polynomial.map_add,Polynomial.map_mul] at h₁
    exact (dvd_add_right (dvd_mul_of_dvd_right hu _)).mp h₁
  have he := natDegree_eq_zero_of_isUnit (hc.isUnit_of_dvd' hu hv)
  rw [degree_map] at he
  exact ha.ne' he

theorem large_primes : LargePrimes := by
  intro U V h hc
  obtain ⟨S,hf,he⟩ := small_factor h
  have hn : ∀ᶠ p : ℕ in atTop, ∀ A ∈ S, 0 < A.natDegree → ¬ A ∣ atPrime U V p := by
    apply hf.eventually_all.mpr
    intro A _
    by_cases ha : 0 < A.natDegree
    · obtain ⟨m,hm⟩ := (one_prime hc ha).finite.bddAbove
      exact (eventually_gt_atTop m).mono fun _ hp _ h => hp.not_ge (hm h)
    exact Eventually.of_forall fun _ hh => (ha hh).elim
  filter_upwards [hn] with p h₀ hp
  by_contra h'
  obtain ⟨A,hA,ha,hd⟩ := he p hp h'
  exact h₀ A hA ha hd

end Sumsets.Spectra.Pencil
