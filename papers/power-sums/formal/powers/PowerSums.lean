module

public import PrimePowers
public import FourPowers
public import PowerRecovery
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

/-!
# Recovering complex inputs from weighted power sums

Melánová, Sturmfels and Winter, Recovery from Power Sums, Conjectures 6
and 7. In the second statement a permissible permutation preserves the
weights, as specified by the stabilizer in the conjectured count.

The exceptional polynomial depends on the weights and exponents.
Every competing input is quantified after the nonvanishing condition.
-/

namespace PowerSum
open MvPolynomial

variable {ι : Type} [Fintype ι] [Nonempty ι]

/-- Every fixed list of positive real weights is allowed, including repetitions. -/
theorem weighted_recovery (A : Finset ℕ) (hp : ∀ k ∈ A, 0 < k)
    (hcard : Fintype.card ι < A.card) (hgcd : A.gcd id = 1)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) :
    ∃ D : MvPolynomial ι ℂ, D ≠ 0 ∧ (∃ x : ι → ℂ, eval x D ≠ 0) ∧
      ∀ x : ι → ℂ, eval x D ≠ 0 → Function.Injective x ∧ ∀ y : ι → ℂ,
        (∀ k ∈ A, (∑ i, (w i : ℂ) * x i ^ k) = ∑ i, (w i : ℂ) * y i ^ k) ↔
          ∃ σ : Equiv.Perm ι, (∀ i, w i = w (σ i)) ∧ ∀ i, y i = x (σ i) := by
  have hn (i : ι) : (w i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hw i).ne'
  have hs : Separated (fun i => (w i : ℂ)) := by
    intro i j k hk he
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.ofReal_inj] at he
    exact congrArg Complex.ofReal ((pow_left_inj₀ (hw i).le (hw j).le hk.ne').mp he)
  simpa only [Complex.ofReal_inj] using
    separated_recovery A hp hcard hgcd (fun i => (w i : ℂ)) hn hs

/-- Unweighted sums determine the unordered list on a nonempty principal open. -/
theorem unweighted_recovery (A : Finset ℕ) (hp : ∀ k ∈ A, 0 < k)
    (hcard : Fintype.card ι < A.card) (hgcd : A.gcd id = 1) :
    ∃ D : MvPolynomial ι ℂ, D ≠ 0 ∧ (∃ x : ι → ℂ, eval x D ≠ 0) ∧
      ∀ x : ι → ℂ, eval x D ≠ 0 → Function.Injective x ∧ ∀ y : ι → ℂ,
        (∀ k ∈ A, (∑ i, x i ^ k) = ∑ i, y i ^ k) ↔
          ∃ σ : Equiv.Perm ι, ∀ i, y i = x (σ i) := by
  simpa only [Complex.ofReal_one, one_mul, eq_self, implies_true, true_and] using
    weighted_recovery A hp hcard hgcd (fun _ => 1) (fun _ => one_pos)

omit [Fintype ι] [Nonempty ι] in
private theorem count_orbit {x : ι → ℂ} (hx : Function.Injective x)
    (p : Equiv.Perm ι → Prop) (q : (ι → ℂ) → Prop)
    (h : ∀ y, q y ↔ ∃ σ : Equiv.Perm ι, p σ ∧ ∀ i, y i = x (σ i)) :
    Nat.card {y // q y} = Nat.card {σ // p σ} := by
  let f : {σ // p σ} → {y // q y} :=
    fun σ => ⟨x ∘ σ.val, (h _).mpr ⟨σ.val, σ.property, fun _ => rfl⟩⟩
  have hb : Function.Bijective f := by
    constructor
    · intro σ τ he
      exact Subtype.ext (Equiv.ext fun i => hx (congrFun (congrArg Subtype.val he) i))
    · rintro ⟨y, hy⟩
      obtain ⟨σ, hs, he⟩ := (h y).mp hy
      exact ⟨⟨σ, hs⟩, Subtype.ext (funext fun i => (he i).symm)⟩
  exact (Nat.card_congr (Equiv.ofBijective f hb)).symm

/-- The generic number of labelled solutions is the order of the stabilizer. -/
theorem weighted_count (A : Finset ℕ) (hp : ∀ k ∈ A, 0 < k)
    (hcard : Fintype.card ι < A.card) (hgcd : A.gcd id = 1)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) :
    ∃ D : MvPolynomial ι ℂ, D ≠ 0 ∧ ∀ x : ι → ℂ, eval x D ≠ 0 →
      Nat.card {y : ι → ℂ // ∀ k ∈ A, (∑ i, (w i : ℂ) * x i ^ k) =
        ∑ i, (w i : ℂ) * y i ^ k} = Nat.card {σ : Equiv.Perm ι // ∀ i, w i = w (σ i)} := by
  obtain ⟨D, hD, _, h⟩ := weighted_recovery A hp hcard hgcd w hw
  refine ⟨D, hD, fun x hx => ?_⟩
  exact count_orbit (h x hx).1 _ _ (h x hx).2

/-- For equal weights the count is n factorial. -/
theorem unweighted_count (A : Finset ℕ) (hp : ∀ k ∈ A, 0 < k)
    (hcard : Fintype.card ι < A.card) (hgcd : A.gcd id = 1) :
    ∃ D : MvPolynomial ι ℂ, D ≠ 0 ∧ ∀ x : ι → ℂ, eval x D ≠ 0 →
      Nat.card {y : ι → ℂ // ∀ k ∈ A, (∑ i, x i ^ k) = ∑ i, y i ^ k} =
        (Fintype.card ι).factorial := by
  obtain ⟨D, hD, _, h⟩ := unweighted_recovery A hp hcard hgcd
  refine ⟨D, hD, fun x hx => ?_⟩
  let q (y : ι → ℂ) := ∀ k ∈ A, (∑ i, x i ^ k) = ∑ i, y i ^ k
  have hc := count_orbit (h x hx).1 (fun _ => True) q (by
    simpa only [true_and] using (h x hx).2)
  have e : {σ : Equiv.Perm ι // True} ≃ Equiv.Perm ι :=
    ⟨Subtype.val, fun σ => ⟨σ, trivial⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr e, Nat.card_perm, Nat.card_eq_fintype_card (α := ι)] at hc
  exact hc

end PowerSum
