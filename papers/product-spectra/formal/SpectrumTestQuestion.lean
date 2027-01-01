module

public import SpectrumListQuestion

/-! Proposition 5. The final ratio is existential so that no root selection is needed. -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Pointwise
namespace Sumsets.Spectra.Many

/-- Ratios satisfying the first test at every positive argument. -/
@[expose] def Permit (D : Data) (d t : ℝ) : Prop :=
  t ≤ D.W ∧ ∀ i ∈ D.I, 0 < D.a i → D.a i*t ≤ t-i ∧ d ≤ value i (D.a i) t

@[expose] def Endpoints (D : Data) (d : ℝ) : Prop :=
  Permit D d D.W ∧ ∀ z ∈ D.I, D.a z = 0 → Permit D d z

/-- Absolute time, accumulated length and heights just before the next jump. -/
structure Entry where
  p : ℝ
  J : ℝ
  V : ℝ → ℝ

@[expose] def Entry.floors (P : Entry) (D : Data) : Prop :=
  ∀ i ∈ D.I, D.a i*P.p ≤ P.V i

@[expose] def beginAt (D : Data) (r p : ℝ) : Entry :=
  ⟨p, (D.base+D.W-1)/D.W*r, fun i => D.M i*r⟩

@[expose] def Step (D : Data) (d c : ℝ) (P R : Entry) : Prop :=
  ∃ b, 0 < P.p ∧ c ≤ b ∧ D.growth*P.p ≤ b ∧ b ≤ D.W*P.p ∧ b ≤ R.p ∧
    P.floors D ∧ P.J+d*(P.p+b) ≤ 2*P.p ∧ R.J = P.J+b-P.p ∧
    ∀ i ∈ D.I, R.V i = max (P.V i) (b-i*P.p)

/-- A fixed-length list of jumps. The right endpoint of one jump may start the next. -/
inductive Chain (D : Data) (d c : ℝ) : ℕ → Entry → Entry → Prop
  | nil (P) : Chain D d c 0 P P
  | snoc {n P R Q} : Chain D d c n P R → Step D d c R Q → Chain D d c (n+1) P Q

@[expose] def cut (D : Data) (j : ℝ) := D.a j/D.M j

/-- The terminal budget can be tested at any permitted ratio. -/
@[expose] def Trip (D : Data) (d j : ℝ) : Prop :=
  ∃ (r p : ℝ) (B Q : Entry) (m n : ℕ),
    0 < r ∧ r ≤ p ∧ r ≤ cut D j ∧
    Chain D d (cut D j) m (beginAt D r p) B ∧
    B.p = 1 ∧ B.floors D ∧ B.V j = D.a j ∧
    Chain D d (cut D j) n B Q ∧ Q.floors D ∧
    (∃ i ∈ D.I, 0 < D.a i ∧ D.a i * Q.p ≤ D.M i) ∧
    ∃ t, Permit D d t ∧ Q.J ≤ (2-d*(1+t))*Q.p

@[expose] def Test (D : Data) (d : ℝ) : Prop :=
  Endpoints D d ∧ ∀ j ∈ D.I, 0 < D.a j → Trip D d j

@[expose] def FiniteTest : Prop :=
  ∀ (D : Data) (d : ℝ), 0 ≤ d → (D.AtLeast d ↔ Test D d)

/-- Powers are enough to state the two count bounds. -/
@[expose] def Counts : Prop :=
  ∀ (D : Data) (d : ℝ) (j : ℝ), j ∈ D.I → 0 < D.a j →
    ∀ (m n : ℕ) (P B Q : Entry),
      Chain D d (cut D j) m P B → B.p = 1 → Chain D d (cut D j) n B Q →
      (∃ i ∈ D.I, 0 < D.a i ∧ D.a i * Q.p ≤ D.M i) →
      D.growth^(m-1)*cut D j ≤ 1 ∧ ∃ i ∈ D.I, 0 < D.a i ∧ D.growth^n*cut D i ≤ 1

end Sumsets.Spectra.Many
