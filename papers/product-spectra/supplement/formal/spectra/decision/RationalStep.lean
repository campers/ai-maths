module

public import RationalHeights

/-! The normalization respects a jump and all of its weak constraints. -/

@[expose] public section
namespace Sumsets.Spectra.Decide

open Many Cases

namespace Stage

def gate (S : Stage) (B : Book) (d c : ℚ) (b s : Form) : Cases :=
  conj (atom (S.unit.scale c) b) <|
  conj (atom b s) <|
  conj (atom (S.p.scale B.growth) b) <|
  conj (atom b (S.p.scale B.W)) <|
  conj (S.floors B) <|
    atom (S.J.plus ((S.p.plus b).scale d)) (S.p.scale 2)

def jump (S : Stage) (b s : Form) : Stage :=
  ⟨S.unit,S.t,s,(S.J.plus b).sub S.p,
    fun i => (S.V i).join (b.sub (S.p.scale i))⟩

variable {B : Book} {D : Data} {v : List ℝ} {u t : ℝ} {P : Entry} {S : Stage}
variable {b s : Form} {β σ : ℝ}

theorem tracks.gate (e : S.tracks B v u t P) (h : Matches B D) (hu : 0 < u)
    (d c : ℚ) (hc : 0 < (c : ℝ)) (hb : b.atPoint v = u*β) (hs : s.atPoint v = u*σ) :
    (S.gate B d c b s).holds v ↔ Finite.allow D d c P β σ := by
  have wt : (B.W:ℝ)*(u*P.p) = u*(D.W*P.p) := by rw [h.width]; ring
  have gt : (B.growth:ℝ)*(u*P.p) = u*(D.growth*P.p) := by rw [h.growth]; ring
  have ee : u*P.J + d*(u*P.p + u*β) = u*(P.J + d*(P.p+β)) := by ring
  have cc : (c:ℝ)*u = u*c := mul_comm _ _
  have sc : (2:ℝ)*(u*P.p) = u*(2*P.p) := by ring
  simp only [Stage.gate,conj_iff,atom_iff,Form.scale_val,Form.plus_val,
    e.floors h hu,e.1,e.2.2.1,e.2.2.2.1,hb,hs,Rat.cast_ofNat,wt,gt,ee,cc,sc,
    mul_le_mul_iff_right₀ hu,Finite.allow]
  refine ⟨fun h' => ⟨?_,h'⟩,fun h' => h'.2⟩
  exact pos_of_mul_pos_right ((hc.trans_le h'.1).trans_le h'.2.2.2.1) D.wp.le

theorem tracks.jump (e : S.tracks B v u t P) (hu : 0 < u)
    (hb : b.atPoint v = u*β) (hs : s.atPoint v = u*σ) :
    (S.jump b s).tracks B v u t (Finite.advance P β σ) := by
  refine ⟨e.1,e.2.1,hs,?_,?_⟩
  · simp only [Stage.jump,Form.sub_val,Form.plus_val,e.2.2.2.1,hb,e.2.2.1,Finite.advance]
    ring
  intro i hi
  simp only [Stage.jump,Height.read,Form.sub_val,Form.scale_val,e.2.2.2.2 i hi,hb,e.2.2.1,
    Finite.advance,mul_max_of_nonneg _ _ hu.le]
  rw [mul_sub,mul_left_comm (i:ℝ) u]

/-- Allocate the endpoint and next start, then eliminate both. -/
def step (B : Book) (d c : ℚ) (K : Stage → Cases) (S : Stage) : Cases :=
  let b := Form.var.weaken
  let s := Form.var
  (conj (S.extend.gate B d c b s) (K (S.extend.jump b s))).reduce.reduce

def run (B : Book) (d c : ℚ) (S : Stage) : ℕ → (Stage → Cases) → Cases
  | 0, K => K S
  | n+1, K => run B d c S n (step B d c K)

def Correct (B : Book) (u t : ℝ) (K : Stage → Cases) (R : Entry → Prop) : Prop :=
  ∀ ⦃S : Stage⦄ ⦃P : Entry⦄ ⦃v : List ℝ⦄, S.tracks B v u t P → ((K S).holds v ↔ R P)

theorem Correct.step {K : Stage → Cases} {R : Entry → Prop} (hk : Correct B u t K R)
    (h : Matches B D) (hu : 0 < u) (d c : ℚ) (hc : 0 < (c : ℝ)) :
    Correct B u t (Stage.step B d c K)
      (fun P => ∃ b s, Finite.allow D d c P b s ∧ R (Finite.advance P b s)) := by
  intro S P v e
  simp only [Stage.step,reduce_iff,conj_iff]
  have go (x y β σ : ℝ) (hx : x = u*β) (hy : y = u*σ) :=
    let g := e.extend x y
    let hb : Form.var.weaken.atPoint (y::x::v) = u*β := by simp [hx]
    let hs : Form.var.atPoint (y::x::v) = u*σ := by simp [hy]
    and_congr (g.gate h hu d c hc hb hs) (hk (g.jump hu hb hs))
  constructor
  · rintro ⟨x,y,hxy⟩
    exact ⟨x/u,y/u,(go x y _ _ (mul_div_cancel₀ _ hu.ne').symm
      (mul_div_cancel₀ _ hu.ne').symm).mp hxy⟩
  rintro ⟨β,σ,hbs⟩
  exact ⟨_,_,(go _ _ β σ rfl rfl).mpr hbs⟩

theorem tracks.run (e : S.tracks B v u t P) (h : Matches B D) (hu : 0 < u)
    (d c : ℚ) (hc : 0 < (c : ℝ)) (n : ℕ) {K : Stage → Cases} {R : Entry → Prop}
    (hk : Correct B u t K R) :
    (Stage.run B d c S n K).holds v ↔ Finite.walk D d c P n R := by
  induction n generalizing K R with
  | zero => exact hk e
  | succ n ih => exact ih (hk.step h hu d c hc)

end Stage

end Sumsets.Spectra.Decide
