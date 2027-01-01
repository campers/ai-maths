module

public import SpectrumAlgebraicQuestion
public import SpectrumAllQuestion

/-! A finite test on arbitrary input data and the four assertions of Theorem 1. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Finite
open Sumsets.Spectra.Many


/-- A coarse bound obtained by Bernoulli's inequality, used only at positive rows. -/
@[expose] def limit (D : Data) (i : ℝ) : ℕ :=
  ⌈(1/cut D i-1)/(D.growth-1)⌉₊

/-- All heights are computed from two scalar choices at each step. -/
@[expose] def advance (P : Entry) (b t : ℝ) : Entry :=
  ⟨t,P.J+b-P.p,fun i => max (P.V i) (b-i*P.p)⟩

@[expose] def allow (D : Data) (d c : ℝ) (P : Entry) (b t : ℝ) : Prop :=
  0 < P.p ∧ c ≤ b ∧ b ≤ t ∧ D.growth * P.p ≤ b ∧ b ≤ D.W * P.p ∧
    P.floors D ∧ P.J + d*(P.p+b) ≤ 2*P.p

/-- Unroll at the given length. K is the test to make upon arrival. -/
@[expose] def walk (D : Data) (d c : ℝ) (P : Entry) : ℕ → (Entry → Prop) → Prop
  | 0, K => K P
  | m+1, K => walk D d c P m (fun Q =>
    ∃ b t : ℝ, allow D d c Q b t ∧ K (advance Q b t))

@[expose] def finish (D : Data) (d : ℝ) (Q : Entry) : Prop :=
  Q.floors D ∧ (∃ i ∈ D.I, 0 < D.a i ∧ D.a i*Q.p ≤ D.M i) ∧
    ∃ t, Permit D d t ∧ Q.J ≤ (2-d*(1+t)) * Q.p

@[expose] def visit (D : Data) (d j : ℝ) : Prop :=
  ∃ m ≤ limit D j + 1, ∃ i ∈ D.I, 0 < D.a i ∧ ∃ n ≤ limit D i,
    ∃ r p : ℝ, 0 < r ∧ r ≤ p ∧ r ≤ cut D j ∧
      walk D d (cut D j) (beginAt D r p) m (fun B =>
        B.p = 1 ∧ B.floors D ∧ D.a j = B.V j ∧
          walk D d (cut D j) B n (finish D d))

@[expose] def bounded (D : Data) (d : ℝ) : Prop :=
  Endpoints D d ∧ ∀ j ∈ D.I, 0 < D.a j → visit D d j

/-- Empty or all-zero data, or the inequalities (4) with positive first value. -/
@[expose] def accepts (W : ℝ) (I : Set ℝ) (a : ℝ → ℝ) (d : ℝ) : Prop :=
  ((∀ i ∈ I, a i = 0) ∧ d ≤ 2/(1+W)) ∨
    ∃ (x : ℝ) (hf : I.Finite) (h : First W I a x)
      (hc : ∀ i ∈ I, i < W ∧ 0 ≤ a i ∧ a i ≤ (W-i)/W)
      (hp : ∀ i ∈ I, ∀ j ∈ I, i < j →
        (1-a j)/j ≤ (1-a i)/i ∧ a j/(W-j) ≤ a i/(W-i)),
      bounded ⟨W,I,a,x,hf,h,hc,hp⟩ d

@[expose] def Criterion : Prop :=
  ∀ (W : ℝ) (I : Set ℝ) (a : ℝ → ℝ), 1 < W → I.Finite → I ⊆ Ico 1 W →
    ∀ d : ℝ, 0 ≤ d →
      (((levels W I a).Nonempty ∧ ENNReal.ofReal d ≤ dimH (levels W I a)) ↔ accepts W I a d) ∧
      ∀ l u : ℝ, l < u →
        (((levels W I a ∩ Ioo l u).Nonempty ∧
          ENNReal.ofReal d ≤ dimH (levels W I a ∩ Ioo l u)) ↔ accepts W I a d)

@[expose] def Small : Prop :=
  ∀ W : ℝ, 1 < W → Alg.Rational W → ∀ (I : Set ℝ) (a : ℝ → ℝ), I.Finite → I.ncard ≤ 2 →
    (∀ i ∈ I, i ∈ Ico 1 W ∧ Alg.Rational i ∧ Alg.Rational (a i)) →
    (levels W I a).Nonempty → Alg.Rational (dimH (levels W I a)).toReal

@[expose] def TheoremOne : Prop :=
  Criterion ∧ Alg.AlgebraicDimension ∧ Small ∧ AllDegrees.EveryDegree

end Sumsets.Spectra.Finite
