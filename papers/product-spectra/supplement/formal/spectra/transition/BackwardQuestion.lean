module

public import SpectrumTailQuestion

/-! The backward equations and product in Proposition 8. Only the first n+2 costs matter. -/

public section
noncomputable section
open Set
namespace Sumsets.Spectra.IntegerFamily.Inverse
open Sumsets.Spectra.Three Sumsets.Spectra.Three.Family Sumsets.Spectra.Degrees

/-- The cost at the third prescribed argument. -/
@[expose] def hZ (c t : ℝ) := (t-1)/((t-5)/c-1)

/-- The first admissible ratio at or above the threshold. -/
@[expose] def reaches (d c t : ℝ) : Prop :=
  5/(1-c) ≤ t ∧ d*(1+t) ≤ 2-hZ c t

@[expose] def firstHit (d c t : ℝ) : Prop :=
  reaches d c t ∧ ∀ s, reaches d c s → t ≤ s

/-- The full recurrence in (14), with x = 3, a = 1/4. -/
@[expose] def Φ (d s : ℝ) := (1-d)*(2-s)/(4*(2-s-4*d))

/-- The backward equations impose no bounds on the unknown real preimages. -/
structure Equations (c d : ℝ) (n : ℕ) (u : ℕ → ℝ) : Prop where
  initial : u 0 = 587/638
  step : ∀ i, 1 ≤ i → i ≤ n → u (i+1) = Φ d (u i)
  terminal : ∃ t, firstHit d c t ∧ u (n+1) = hZ c t

/-- All the denominators and the terminal equality are certified separately. -/
structure Costs (c d : ℝ) (n : ℕ) (u : ℕ → ℝ) : Prop where
  initial : u 0 = 587/638
  range : ∀ i ≤ n+1, u i ∈ Ioo (1/4) 1
  step : ∀ i, 1 ≤ i → i ≤ n → u (i+1) = Φ d (u i)
  terminal : ∃ t, firstHit d c t ∧ u (n+1) = hZ c t ∧ u (n+1) = 2-d*(1+t)

@[expose] def value (n : ℕ) (u : ℕ → ℝ) :=
  (587/638+2)/(u (n+1)-1/4) *
    ∏ i ∈ Finset.range n, (u (i+1)+2)/(u (i+1)-1/4)

@[expose] def B (n : ℕ) (c d : ℝ) :=
  sInf {v : ℝ | ∃ u, Equations c d n u ∧ v = value n u}

/-- Full-length terminal equation of §9. -/
@[expose] def hit (n : ℕ) (c d : ℝ) : Prop :=
  d ∈ Ioo second.low second.D ∧ firstHit d c (second.t d n) ∧ second.s d n = hZ c (second.t d n)

@[expose] def δ (n : ℕ) (c : ℝ) := sInf {d | hit n c d}
@[expose] def P (n : ℕ) (c : ℝ) := second.P (δ n c) n

/-- The two formulas (19)–(20), including the branch at equality. -/
@[expose] def PropositionEight : Prop :=
  ∀ (N : ℝ) (n : ℕ), 66822 ≤ N → 1 ≤ n →
    let c := cOf N
    let q := qOf N
    let D := Icc (δ n c) (δ (n+1) c)
    (∀ d, hit n c d ↔ d = δ n c) ∧
    δ n c < δ (n+1) c ∧
    (∀ d ∈ D, (∃ u, Equations c d n u) ∧
      ∀ u, Equations c d n u → Costs c d n u ∧ B n c d = value n u ∧
        ∀ v, Equations c d n v → ∀ i ≤ n+1, u i = v i) ∧
    ContinuousOn (B n c) D ∧ StrictMonoOn (B n c) D ∧
    B n c (δ n c) = second.ell*P n c ∧ B n c (δ (n+1) c) = P (n+1) c ∧
    second.ell*P n c < P (n+1) c ∧
    (P n c ≤ q → q ≤ second.ell*P n c → dim N = δ n c) ∧
    (second.ell*P n c < q → q < P (n+1) c →
      dim N ∈ Ioo (δ n c) (δ (n+1) c) ∧
      ∀ d ∈ Ioo (δ n c) (δ (n+1) c), B n c d = q ↔ d = dim N)

end Sumsets.Spectra.IntegerFamily.Inverse
