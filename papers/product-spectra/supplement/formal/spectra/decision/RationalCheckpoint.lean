module

public import RationalStep

/-! Check the prescribed value at time one, then fix the final scaled time to one. -/

@[expose] public section
namespace Sumsets.Spectra.Decide

open Cases Many

namespace Stage

def terminal (B : Book) (d : ℚ) (S : Stage) : Cases :=
  conj (S.floors B) <|
  conj (equal S.p (.lit 1)) <|
  atom S.J ((Form.lit 2).sub ((Form.lit 1 |>.plus S.t).scale d))

def stop (D : Data) (d u t : ℝ) (Q : Entry) : Prop :=
  Q.floors D ∧ u*Q.p = 1 ∧ u*Q.J ≤ 2-d*(1+t)

def checkpoint (B : Book) (d j : ℚ) (n : ℕ) (S : Stage) : Cases :=
  conj (equal S.p S.unit) <|
  conj (S.floors B) <|
  conj ((S.V j).atMost (S.unit.scale (B.a j))) <|
  run B d (B.cut j) S n (terminal B d)

def visit (D : Data) (d j u t : ℝ) (n : ℕ) (P : Entry) : Prop :=
  P.p = 1 ∧ P.floors D ∧ P.V j = D.a j ∧
    Finite.walk D d (cut D j) P n (stop D d u t)

variable {B : Book} {D : Data} {j : ℚ} {u t : ℝ}

theorem terminal_spec (h : Matches B D) (hu : 0 < u) (d : ℚ) :
    Correct B u t (terminal B d) (stop D d u t) := by
  intro S P v e
  simp only [terminal,conj_iff,e.floors h hu,equal_iff,atom_iff,Form.sub_val,Form.plus_val,
    Form.scale_val,Form.lit_val,e.2.2.1,e.2.2.2.1,e.2.1,Rat.cast_one,Rat.cast_ofNat,stop]

theorem checkpoint_spec (h : Matches B D) (hu : 0 < u)
    (hj : j ∈ B.I) (ha : 0 < D.a j) (d : ℚ) (n : ℕ) :
    Correct B u t (checkpoint B d j n) (visit D d j u t n) := by
  intro S P v e
  have hp : 0 < (B.cut j : ℝ) := by rw [h.cut hj]; exact cut_pos (h.mem _ hj) ha
  have he : u*P.p = u ↔ P.p = 1 := mul_eq_left₀ hu.ne'
  simp only [checkpoint,conj_iff,equal_iff,e.floors h hu,Height.atMost_iff,e.2.2.2.2 j hj,
    Form.scale_val,h.value _ hj,e.1,e.2.2.1,he,e.run h hu d (B.cut j) hp n (terminal_spec (t:=t) h hu d),
    h.cut hj,visit]
  refine and_congr_right fun hone => and_congr_right fun hfl => and_congr_left fun _ => ?_
  rw [mul_comm (D.a j),mul_le_mul_iff_right₀ hu]
  have he' := hfl _ (h.mem _ hj)
  rw [hone,mul_one] at he'
  exact ⟨fun h₁ => le_antisymm h₁ he',fun h₁ => h₁.le⟩

theorem stop_respects (D : Data) (d u t : ℝ) :
    Finite.respects D (stop D d u t) := by
  rintro P Q e ⟨hf,ht,hj⟩
  exact ⟨e.floors hf,by rwa [← e.time],by rwa [← e.cost]⟩

theorem visit_respects (d u t j : ℝ) (hj : j ∈ D.I) (n : ℕ) :
    Finite.respects D (visit D d j u t n) := by
  rintro P Q e ⟨hp,hf,hv,hw⟩
  exact ⟨e.time.symm.trans hp,e.floors hf,(e.height j hj).symm.trans hv,
    Finite.walk_respects (stop_respects D d u t) n e hw⟩

end Stage

end Sumsets.Spectra.Decide
