module

public import RationalLengths

/-! Decision procedure on a rational ordinary order, finite list of arguments and rational trial dimension. -/

@[expose] public section
namespace Sumsets.Spectra.Decide

open Set MeasureTheory

def valid (W : ℚ) (I : List ℚ) (a : ℚ → ℚ) (x : ℚ) : Bool :=
  decide (1 ≤ x ∧ x < W ∧ 0 < a x) &&
  I.all (fun y => decide (x ≤ y)) &&
  I.all (fun i => decide (i < W ∧ 0 ≤ a i ∧ a i ≤ (W-i)/W)) &&
  I.all fun i => I.all fun j => decide (i < j →
    (1-a j)/j ≤ (1-a i)/i ∧ a j/(W-j) ≤ a i/(W-i))

/-- The list may be empty, unsorted or contain repeated arguments.
Each argument has a single prescribed value. -/
def answer (W : ℚ) (I : List ℚ) (a : ℚ → ℚ) (d : ℚ) : Bool :=
  (I.all (fun i => decide (a i = 0)) && decide (d ≤ 2/(1+W))) ||
  I.any fun x => valid W I a x && Book.test ⟨W,I,a,x⟩ d

def slice (W : ℚ) (I : List ℚ) (a : ℚ → ℚ) : Set ℝ :=
  {z ∈ Exact (1+(W:ℝ)) | ∀ i ∈ I, f z i = (a i:ℝ)}

def Decision : Prop :=
  ∀ (W : ℚ) (I : List ℚ) (a : ℚ → ℚ) (d : ℚ),
    1 < W → (∀ i ∈ I, 1 ≤ i ∧ i < W) → 0 ≤ d →
      (answer W I a d ↔ (slice W I a).Nonempty ∧ ENNReal.ofReal d ≤ dimH (slice W I a)) ∧
      ∀ l u : ℝ, l < u →
        (answer W I a d ↔ (slice W I a ∩ Ioo l u).Nonempty ∧
          ENNReal.ofReal d ≤ dimH (slice W I a ∩ Ioo l u))

end Sumsets.Spectra.Decide
