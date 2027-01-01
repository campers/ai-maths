module

public import RationalProject

/-! Choose the last allowed slope by a rational minimum, including the boundary. -/

@[expose] public section
namespace Sumsets.Spectra.Decide

namespace Row

def ceiling (W : ℚ) : Row → ℚ
  | [] => W
  | f::fs => min f.origin (ceiling W fs)

theorem ceiling_spec (W : ℚ) (A : Row) (x : ℝ) :
    x ≤ (ceiling W A : ℝ) ↔ x ≤ W ∧ ∀ f ∈ A, x ≤ f.atPoint [] := by
  induction A with
  | nil => simp [ceiling]
  | cons f fs ih =>
    simp only [ceiling,Rat.cast_min,le_min_iff,Form.origin_val,ih,List.forall_mem_cons]
    tauto

def test (S : Row) (t : ℚ) : Bool :=
  S.all fun f => decide (0 ≤ f.head*t + f.tail.origin)

theorem test_iff (S : Row) (t : ℚ) : test S t ↔ holds S [(t:ℝ)] := by
  simp only [test,List.all_eq_true,decide_eq_true_eq,holds]
  refine forall_congr' fun f => forall_congr' fun _ => ?_
  rw [Form.expand,← Form.origin_val]
  norm_cast

/-- The side condition may be nonlinear. Its feasible set must be upward closed up to W. -/
def solve (W : ℚ) (check : ℚ → Bool) (S : Row) : Bool :=
  let t := ceiling W (upper S)
  check t && test S t

theorem solve_iff {W : ℚ} {check : ℚ → Bool} {P : ℝ → Prop}
    (hc : ∀ t : ℚ, check t ↔ P t) (hw : ∀ x, P x → x ≤ W)
    (up : ∀ x y, P x → x ≤ y → y ≤ W → P y) (S : Row) :
    solve W check S ↔ ∃ t : ℝ, P t ∧ holds S [t] := by
  let r := ceiling W (upper S)
  change (check r && test S r) = true ↔ _
  rw [Bool.and_eq_true,hc,test_iff]
  constructor
  · exact fun h => ⟨r,h⟩
  rintro ⟨t,ht,hs⟩
  obtain ⟨hz,hl,hu⟩ := (split S t []).mp hs
  have htr : t ≤ r := (ceiling_spec W _ t).mpr ⟨hw t ht,hu⟩
  obtain ⟨hrw,hru⟩ := (ceiling_spec W (upper S) r).mp le_rfl
  exact ⟨up _ _ ht htr hrw,(split S r []).mpr ⟨hz,fun f hf => (hl f hf).trans htr,hru⟩⟩

end Row

end Sumsets.Spectra.Decide
