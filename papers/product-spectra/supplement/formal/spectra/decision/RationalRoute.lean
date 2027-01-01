module

public import RationalStart

/-! A Boolean test for one prescribed visit with fixed lengths on either side. -/

@[expose] public section
namespace Sumsets.Spectra.Decide

open Many Cases

namespace Stage

/-- The variables from the outside in are t, u = 1/Q, r/Q and p/Q. -/
def route (B : Book) (d j : ℚ) (m n : ℕ) : Cases :=
  let a := Form.var.extend
  let t := Form.var.weaken.extend
  let r := Form.var.weaken
  let p := Form.var
  let S := start B a t r p
  let path := run B d (B.cut j) S m (checkpoint B d j n)
  (conj (safeUnit B Form.var) (conj (enter B j a r p) path).reduce.reduce).reduce

def tryPair (B : Book) (d j : ℚ) (m n : ℕ) : Bool :=
  (route B d j m n).solve B.W (B.permit d)

def normalized (D : Data) (d j t : ℝ) (m n : ℕ) : Prop :=
  ∃ u, safe D u ∧ ∃ r p, initial D j r p ∧
    Finite.walk D d (cut D j) (beginAt D r p) m (visit D d j u t n)

variable {B : Book} {D : Data} {d j : ℚ}

theorem route_spec (h : Matches B D) (hj : j ∈ B.I) (ha : 0 < D.a j)
    (d : ℚ) (t : ℝ) (m n : ℕ) :
    (route B d j m n).holds [t] ↔ normalized D d j t m n := by
  have hp : 0 < (B.cut j : ℝ) := by rw [h.cut hj]; exact cut_pos (h.mem _ hj) ha
  simp only [route,reduce_iff,conj_iff,safe_spec h,Form.var_val,normalized]
  refine exists_congr fun u => and_congr_right fun hs => ?_
  have hu := hs.positive
  have go (x y r p : ℝ) (hx : x = u*r) (hy : y = u*p) :=
    let a : Form.var.extend.atPoint [y,x,u,t] = u := by simp
    let q : Form.var.weaken.extend.atPoint [y,x,u,t] = t := by simp
    let hr : Form.var.weaken.atPoint [y,x,u,t] = u*r := by simp [hx]
    let he : Form.var.atPoint [y,x,u,t] = u*p := by simp [hy]
    let e := start_tracks h a q hr he
    and_congr (enter_spec h hj hu a hr he)
      (e.run h hu d (B.cut j) hp m (checkpoint_spec h hu hj ha d n))
  constructor
  · rintro ⟨x,y,hxy⟩
    have a := (go x y _ _ (mul_div_cancel₀ _ hu.ne').symm (mul_div_cancel₀ _ hu.ne').symm).mp hxy
    rw [h.cut hj] at a
    exact ⟨_,_,a⟩
  rintro ⟨r,p,hi,hw⟩
  rw [← h.cut hj] at hw
  exact ⟨_,_,(go _ _ r p rfl rfl).mpr ⟨hi,hw⟩⟩

theorem tryPair_iff (h : Matches B D) (hj : j ∈ B.I) (ha : 0 < D.a j)
    (hd : 0 ≤ (d : ℝ)) (hw : Permit D d D.W) (m n : ℕ) :
    tryPair B d j m n ↔ ∃ t, Permit D d t ∧ normalized D d j t m n := by
  have h₁ : ∀ x, Permit D d x → x ≤ B.W := by
    rw [h.width]
    exact fun _ hx => hx.1
  have h₂ : ∀ x y, Permit D d x → x ≤ y → y ≤ B.W → Permit D d y := by
    rw [h.width]
    exact fun _ _ hx => hx.between hw hd
  rw [tryPair,Cases.solve_iff _ (h.permit d) h₁ h₂]
  exact exists_congr fun t => and_congr_right fun _ => route_spec h hj ha d t m n

end Stage

end Sumsets.Spectra.Decide
