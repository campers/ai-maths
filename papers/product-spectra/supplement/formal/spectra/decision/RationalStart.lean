module

public import RationalCheckpoint

/-! Two redundant inequalities enforce the strict initial conditions in a closed system. -/

@[expose] public section
namespace Sumsets.Spectra.Decide

open Many Cases

def safe (D : Data) (u : ℝ) : Prop :=
  ∃ i ∈ D.I, 0 < D.a i ∧ D.a i ≤ D.M i * u

theorem safe.positive {D : Data} {u : ℝ} (h : safe D u) : 0 < u := by
  obtain ⟨i,hi,ha,hb⟩ := h
  exact pos_of_mul_pos_right (ha.trans_le hb) (Data.mp hi).le

def initial (D : Data) (j r p : ℝ) : Prop :=
  r ≤ p ∧ r ≤ cut D j ∧ cut D j ≤ D.W*p ∧ D.a D.x*p ≤ D.M D.x*r

theorem initial.positive {D : Data} {j r p : ℝ} (h : initial D j r p)
    (hc : 0 < cut D j) : 0 < r := by
  have hp := pos_of_mul_pos_right (hc.trans_le h.2.2.1) D.wp.le
  exact pos_of_mul_pos_right ((mul_pos D.ap hp).trans_le h.2.2.2) (Data.mp D.mem).le

namespace Stage

def safeUnit (B : Book) (a : Form) : Cases :=
  Cases.any (B.I.filter fun i => decide (0 < B.a i))
    fun i => atom (.lit (B.a i)) (a.scale (B.M i))

def start (B : Book) (a t r p : Form) : Stage :=
  ⟨a,t,p,r.scale ((B.base+B.W-1)/B.W),fun i => .start (r.scale (B.M i))⟩

def enter (B : Book) (j : ℚ) (a r p : Form) : Cases :=
  conj (atom r p) <|
  conj (atom r (a.scale (B.cut j))) <|
  conj (atom (a.scale (B.cut j)) (p.scale B.W)) <|
    atom (p.scale (B.a B.x)) (r.scale (B.M B.x))

variable {B : Book} {D : Data} {j : ℚ} {a t r p : Form}
variable {v : List ℝ} {u T R P : ℝ}

theorem safe_spec (h : Matches B D) (a : Form) (v : List ℝ) :
    (safeUnit B a).holds v ↔ safe D (a.atPoint v) := by
  simp only [safeUnit,any_iff,List.mem_filter,decide_eq_true_eq,atom_iff,Form.lit_val,
    Form.scale_val,h.M,safe,← h.some_row]
  constructor
  · rintro ⟨i,⟨hi,ha⟩,hc⟩
    rw [h.value i hi] at hc
    exact ⟨i,hi,(h.positive hi).mp ha,hc⟩
  rintro ⟨i,hi,ha,hc⟩
  exact ⟨i,⟨hi,(h.positive hi).mpr ha⟩,by rwa [h.value i hi]⟩

theorem start_tracks (h : Matches B D)
    (ha : a.atPoint v = u) (ht : t.atPoint v = T)
    (hr : r.atPoint v = u*R) (hp : p.atPoint v = u*P) :
    (start B a t r p).tracks B v u T (beginAt D R P) := by
  refine ⟨ha,ht,hp,?_,?_⟩
  · simp only [start,Form.scale_val,hr,Rat.cast_div,Rat.cast_sub,Rat.cast_add,Rat.cast_one,
      h.base,h.width,beginAt]
    ring
  intro i _
  simp only [start,Height.read,Form.scale_val,hr,h.M,beginAt]
  ring

theorem enter_spec (h : Matches B D) (hj : j ∈ B.I) (hu : 0 < u)
    (ha : a.atPoint v = u) (hr : r.atPoint v = u*R) (hp : p.atPoint v = u*P) :
    (enter B j a r p).holds v ↔ initial D j R P := by
  simp only [enter,conj_iff,atom_iff,Form.scale_val,ha,hr,hp,h.M,h.cut hj,h.width,
    h.value _ h.start,h.first,initial]
  rw [mul_comm (cut D j),mul_left_comm D.W u,mul_left_comm (D.a D.x) u,
    mul_left_comm (D.M D.x) u]
  simp only [mul_le_mul_iff_right₀ hu]

end Stage

end Sumsets.Spectra.Decide
