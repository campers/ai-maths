module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

namespace PowerSum

/-- The relation gives `u² ∣ (cv)²` in the quotient. In an integrally closed
domain this forces `u ∣ cv`, contrary to the second hypothesis. -/
theorem frac_non_normal {R : Type*} [CommRing R] (I : Ideal R) [I.IsPrime]
    (u v c f : R) (hr : c * v ^ 2 + f * u ^ 2 ∈ I)
    (hn : ∀ b : R, c * v - b * u ∉ I) : ¬ IsIntegrallyClosed (R ⧸ I) := by
  intro h
  let π := Ideal.Quotient.mk I
  have hd : π u ^ 2 ∣ π (c * v) ^ 2 := by
    refine ⟨π (-c * f), ?_⟩
    rw [← map_pow, ← map_pow, ← map_mul]
    apply Ideal.Quotient.eq.mpr
    convert I.mul_mem_left c hr using 1
    ring
  obtain ⟨b, hb⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hd
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
  apply hn a
  apply Ideal.Quotient.eq.mp
  rw [map_mul _ a, mul_comm _ (π u)]
  exact hb

end PowerSum
